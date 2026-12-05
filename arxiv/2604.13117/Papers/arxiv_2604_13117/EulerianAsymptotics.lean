module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Structure and
   Zero Asymptotics of Differential Operators Associated with Ξ_n and Λ_n", arXiv:2604.13117
   (v1), https://arxiv.org/abs/2604.13117v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13117.EulerianCauchyAsymptotics

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Ratio Asymptotics, Vanishing Correction Terms, and Normalized Logarithmic Derivatives

This module formalizes the remaining complex-analytic limit theorems of Section 9
(`\label{lem:ratio-asymptotics}`, and
`\label{thm:log-derivative-general-sequences}`) of Luc Ramsès Talla Waffo's preprint
*Structure and Zero Asymptotics of Differential Operators Associated with $\Xi_n$ and $\Lambda_n$*
(`arXiv:2604.13117v1`) on the slit domain $\Omega = \mathbb{C} \setminus (-\infty, 1]$.

## Main declarations

* **Ratio asymptotics**:
  - `limitRatio`, `limitRatio_def`, `limitRatio_ne_zero`, `differentiableOn_limitRatio`.
  - `ratioXi_eq_of_mem_slitOmega`, `ratioLambda_eq_of_mem_slitOmega`.
  - `tendstoLocallyUniformlyOn_ratioXi`, `tendstoLocallyUniformlyOn_ratioLambda`.
* **Vanishing of correction terms**:
  - `tendstoLocallyUniformlyOn_correctionXi`, `tendstoLocallyUniformlyOn_correctionLambda`.
* **Normalized logarithmic derivative limit**:
  - `limitLogDeriv`, `limitLogDeriv_def`, `limitLogDeriv_eq`, `differentiableOn_limitLogDeriv`.
  - `tendstoLocallyUniformlyOn_logDeriv_xiTilde`, `tendstoLocallyUniformlyOn_logDeriv_lambdaTilde`.
  - `tendstoLocallyUniformlyOn_logDeriv_iterXi`, `tendstoLocallyUniformlyOn_logDeriv_iterLambda`.

## Source correspondence

* Section 9, Lemma `\label{lem:ratio-asymptotics}` (`article4.tex`, lines 1738–1929):
  `limitRatio`, `ratioXi_eq_of_mem_slitOmega`, `ratioLambda_eq_of_mem_slitOmega`,
  `tendstoLocallyUniformlyOn_ratioXi`, `tendstoLocallyUniformlyOn_ratioLambda`.
* Section 9, Lemma `\label{lem:correction-term-vanishes}` (`article4.tex`, lines 1931–2069):
  `tendstoLocallyUniformlyOn_correctionXi`, `tendstoLocallyUniformlyOn_correctionLambda`.
* Section 9, Theorem `\label{thm:log-derivative-general-sequences}` (`article4.tex`, lines
  2071–2225): `limitLogDeriv`, `tendstoLocallyUniformlyOn_logDeriv_iterXi`,
  `tendstoLocallyUniformlyOn_logDeriv_iterLambda`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Finset Metric Polynomial Set
open scoped Real Topology

namespace Papers.arxiv_2604_13117

/-! ### Section 9: `\label{lem:ratio-asymptotics}` and `\label{lem:correction-term-vanishes}` -/

section RatioAndCorrection

/-- Limiting ratio function $R(z) = -\frac{1}{(\log u(z))^2}$ on $\Omega$
(`article4.tex`, line 1774 & line 1944). -/
noncomputable def limitRatio (z : ℂ) : ℂ := -(1 / (Complex.log (uParam z)) ^ 2)

theorem limitRatio_def (z : ℂ) : limitRatio z = -(1 / (Complex.log (uParam z)) ^ 2) := rfl

theorem limitRatio_ne_zero {z : ℂ} (hz : z ∈ slitOmega) : limitRatio z ≠ 0 := by
  rw [limitRatio_def, neg_ne_zero, one_div]
  exact inv_ne_zero (pow_ne_zero 2 (log_uParam_ne_zero hz))

theorem differentiableOn_limitRatio : DifferentiableOn ℂ limitRatio slitOmega := by
  intro z hz
  have hu : DifferentiableAt ℂ uParam z :=
    differentiableOn_uParam.differentiableAt (isOpen_slitOmega.mem_nhds hz)
  have hlog : DifferentiableAt ℂ (fun w ↦ Complex.log (uParam w)) z :=
    (Complex.hasDerivAt_log (uParam_mem_slitPlane hz)).differentiableAt.comp z hu
  have hd : DifferentiableAt ℂ (fun w ↦ -(1 / (Complex.log (uParam w)) ^ 2)) z :=
    ((differentiableAt_const (1 : ℂ)).div (hlog.pow 2)
      (pow_ne_zero 2 (log_uParam_ne_zero hz))).neg
  exact hd.differentiableWithinAt

/-- Closed formula for $R_n^\Xi(z)$ on $\Omega$ (`\label{lem:ratio-asymptotics}`, line 1760). -/
theorem ratioXi_eq_of_mem_slitOmega {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ slitOmega) :
    ratioXi n z =
      -((1 + Complex.sqrt z) ^ 2 / (16 * (2 * (n : ℂ)) * (2 * (n : ℂ) + 1))) *
        ((eulerianBPoly ℂ (2 * n + 1)).eval (uParam z) /
          (eulerianBPoly ℂ (2 * n - 1)).eval (uParam z)) := by
  have hs0 := sqrt_ne_zero_of_mem_slitOmega hz
  have hs1 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have hB := eulerianBPoly_eval_uParam_ne_zero (2 * n - 1) hz
  have h := ratioXi_eq_eulerianB hn hs0 hs1 hB
  rwa [Complex.sq_sqrt z] at h

/-- Closed formula for $R_n^\Lambda(z)$ on $\Omega$ (`\label{lem:ratio-asymptotics}`, line 1767). -/
theorem ratioLambda_eq_of_mem_slitOmega {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ slitOmega) :
    ratioLambda n z =
      -(((2 ^ (2 * n + 1) - 1 : ℂ) * (1 + Complex.sqrt z) ^ 2) /
          ((2 ^ (2 * n + 3) - 1 : ℂ) * (2 * (n : ℂ) + 1) * (2 * (n : ℂ) + 2))) *
        ((eulerianAPoly ℂ (2 * n + 2)).eval (uParam z) /
          (eulerianAPoly ℂ (2 * n)).eval (uParam z)) := by
  have hs0 := sqrt_ne_zero_of_mem_slitOmega hz
  have hs1 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have hA := eulerianAPoly_eval_uParam_ne_zero (2 * n) hz
  have h := ratioLambda_eq_eulerianA hn hs0 hs1 hA
  rwa [Complex.sq_sqrt z] at h

private lemma tendstoLocallyUniformlyOn_comp_uParam {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop puncturedSlitDisk) :
    TendstoLocallyUniformlyOn (fun m z ↦ F m (uParam z)) (fun z ↦ f (uParam z))
      atTop slitOmega := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega]
  intro K hK_sub hK
  have hu_cont : ContinuousOn uParam K := differentiableOn_uParam.continuousOn.mono hK_sub
  have hK_im : IsCompact (uParam '' K) := hK.image_of_continuousOn hu_cont
  have hK_im_sub : uParam '' K ⊆ puncturedSlitDisk := by
    rintro w ⟨z, hz, rfl⟩
    exact uParam_mem_puncturedSlitDisk (hK_sub hz)
  have hu_unif :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_puncturedSlitDisk).mp hF
      (uParam '' K) hK_im_sub hK_im
  rw [Metric.tendstoUniformlyOn_iff] at hu_unif ⊢
  intro ε hε
  filter_upwards [hu_unif ε hε] with m hm z hz
  exact hm (uParam z) (mem_image_of_mem uParam hz)

private lemma tendstoLocallyUniformlyOn_comp_atTop {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hF : TendstoLocallyUniformlyOn F f atTop U) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    TendstoLocallyUniformlyOn (fun n z ↦ F (g n) z) f atTop U := by
  intro u hu x hx
  obtain ⟨t, ht, hmem⟩ := hF u hu x hx
  exact ⟨t, ht, hg.eventually hmem⟩

private lemma tendstoUniformlyOn_congr_eq {ι : Type*} {p : Filter ι} {K : Set ℂ}
    {F G : ι → ℂ → ℂ} {f g : ℂ → ℂ}
    (hF : TendstoUniformlyOn F f p K)
    (hFG : ∀ᶠ n in p, ∀ z ∈ K, F n z = G n z)
    (hfg : ∀ z ∈ K, f z = g z) :
    TendstoUniformlyOn G g p K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  filter_upwards [hF ε hε, hFG] with n hn hEq z hz
  rw [← hfg z hz, ← hEq z hz]
  exact hn z hz

private lemma tendstoUniformlyOn_mul_of_isCompact {ι : Type*} {p : Filter ι} {K : Set ℂ}
    (hK : IsCompact K) {F G : ι → ℂ → ℂ} {f g : ℂ → ℂ}
    (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hF : TendstoUniformlyOn F f p K) (hG : TendstoUniformlyOn G g p K) :
    TendstoUniformlyOn (fun n z ↦ F n z * G n z) (fun z ↦ f z * g z) p K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨zf, _, hzf⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hf_cont)
  obtain ⟨zg, _, hzg⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hg_cont)
  set Mf : ℝ := ‖f zf‖ + 1
  set Mg : ℝ := ‖g zg‖ + 1
  have hMf : 0 < Mf := by positivity
  have hMg : 0 < Mg := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF (ε / (2 * Mg)) (by positivity),
    hG (min 1 (ε / (2 * Mf))) (lt_min one_pos (by positivity))] with n hFn hGn z hz
  have hFnz := hFn z hz
  have hGnz := hGn z hz
  rw [dist_eq_norm, norm_sub_rev] at hFnz hGnz
  rw [dist_eq_norm, norm_sub_rev]
  have h1 : ‖f z‖ ≤ Mf := (hzf hz).trans (by dsimp [Mf]; linarith)
  have h2 : ‖G n z‖ ≤ Mg := by
    have h := norm_sub_norm_le (G n z) (g z)
    have hlt1 : ‖G n z - g z‖ < 1 := lt_of_lt_of_le hGnz (min_le_left _ _)
    have hgz : ‖g z‖ ≤ ‖g zg‖ := hzg hz
    dsimp [Mg] at *; linarith
  have hGn_eps : ‖G n z - g z‖ < ε / (2 * Mf) := lt_of_lt_of_le hGnz (min_le_right _ _)
  have hid : F n z * G n z - f z * g z = (F n z - f z) * G n z + f z * (G n z - g z) := by ring
  rw [hid]
  have h3 : ‖F n z - f z‖ * ‖G n z‖ < (ε / (2 * Mg)) * Mg := by
    calc ‖F n z - f z‖ * ‖G n z‖
        ≤ ‖F n z - f z‖ * Mg := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ < (ε / (2 * Mg)) * Mg := mul_lt_mul_of_pos_right hFnz hMg
  have h4 : ‖f z‖ * ‖G n z - g z‖ < Mf * (ε / (2 * Mf)) := by
    calc ‖f z‖ * ‖G n z - g z‖
        ≤ Mf * ‖G n z - g z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < Mf * (ε / (2 * Mf)) := mul_lt_mul_of_pos_left hGn_eps hMf
  have hsum : (ε / (2 * Mg)) * Mg + Mf * (ε / (2 * Mf)) = ε := by
    field_simp [hMf.ne', hMg.ne']; ring
  calc ‖(F n z - f z) * G n z + f z * (G n z - g z)‖
      ≤ ‖(F n z - f z) * G n z‖ + ‖f z * (G n z - g z)‖ := norm_add_le _ _
    _ ≤ ‖F n z - f z‖ * ‖G n z‖ + ‖f z‖ * ‖G n z - g z‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ < (ε / (2 * Mg)) * Mg + Mf * (ε / (2 * Mf)) := add_lt_add h3 h4
    _ = ε := hsum

private lemma tendstoUniformlyOn_add_of_isCompact {ι : Type*} {p : Filter ι} {K : Set ℂ}
    {F G : ι → ℂ → ℂ} {f g : ℂ → ℂ}
    (hF : TendstoUniformlyOn F f p K) (hG : TendstoUniformlyOn G g p K) :
    TendstoUniformlyOn (fun n z ↦ F n z + G n z) (fun z ↦ f z + g z) p K := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε), hG (ε / 2) (half_pos hε)] with n hFn hGn z hz
  have hFnz := hFn z hz
  have hGnz := hGn z hz
  rw [dist_eq_norm, norm_sub_rev] at hFnz hGnz
  rw [dist_eq_norm, norm_sub_rev]
  have hid : F n z + G n z - (f z + g z) = (F n z - f z) + (G n z - g z) := by ring
  rw [hid]
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma tendstoLocallyUniformlyOn_mul {ι : Type*} {p : Filter ι} {U : Set ℂ}
    (hU : IsOpen U) {F G : ι → ℂ → ℂ} {f g : ℂ → ℂ}
    (hf_cont : ContinuousOn f U) (hg_cont : ContinuousOn g U)
    (hF : TendstoLocallyUniformlyOn F f p U) (hG : TendstoLocallyUniformlyOn G g p U) :
    TendstoLocallyUniformlyOn (fun n z ↦ F n z * G n z) (fun z ↦ f z * g z) p U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hF hG ⊢
  intro K hKU hK
  exact tendstoUniformlyOn_mul_of_isCompact hK (hf_cont.mono hKU) (hg_cont.mono hKU)
    (hF K hKU hK) (hG K hKU hK)

private lemma tendstoLocallyUniformlyOn_add {ι : Type*} {p : Filter ι} {U : Set ℂ}
    (hU : IsOpen U) {F G : ι → ℂ → ℂ} {f g : ℂ → ℂ}
    (hF : TendstoLocallyUniformlyOn F f p U) (hG : TendstoLocallyUniformlyOn G g p U) :
    TendstoLocallyUniformlyOn (fun n z ↦ F n z + G n z) (fun z ↦ f z + g z) p U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hF hG ⊢
  intro K hKU hK
  exact tendstoUniformlyOn_add_of_isCompact (hF K hKU hK) (hG K hKU hK)

private lemma tendstoLocallyUniformlyOn_const_seq {ι : Type*} {p : Filter ι} {U : Set ℂ}
    {c : ι → ℂ} {c₀ : ℂ} (hc : Tendsto c p (𝓝 c₀)) :
    TendstoLocallyUniformlyOn (fun n (_ : ℂ) ↦ c n) (fun _ ↦ c₀) p U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε _ _
  refine ⟨U, self_mem_nhdsWithin, ?_⟩
  filter_upwards [hc.eventually (Metric.ball_mem_nhds c₀ hε)] with n hn _ _
  simpa [dist_comm] using Metric.mem_ball.mp hn

private lemma tendstoLocallyUniformlyOn_const_fun {ι : Type*} {p : Filter ι} {U : Set ℂ}
    (f : ℂ → ℂ) :
    TendstoLocallyUniformlyOn (fun (_ : ι) z ↦ f z) f p U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε _ _
  exact ⟨U, self_mem_nhdsWithin, Eventually.of_forall fun _ _ _ ↦ by simp [hε]⟩

private lemma tendsto_one_div_natCast_complex :
    Tendsto (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  rw [dist_zero_right, norm_div, norm_one, Complex.norm_natCast]
  have h1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) h1) hN

private lemma continuousOn_limEulerianFactor (c : ℂ) :
    ContinuousOn (fun z : ℂ ↦ c * (1 - uParam z) / (-Complex.log (uParam z))) slitOmega := by
  refine (continuousOn_const.mul (continuousOn_const.sub differentiableOn_uParam.continuousOn)).div
    (ContinuousOn.clog differentiableOn_uParam.continuousOn
      fun _ hz ↦ uParam_mem_slitPlane hz).neg
    fun z hz ↦ neg_ne_zero.mpr (log_uParam_ne_zero hz)

private lemma exists_pos_min_norm_limitRatio {K : Set ℂ} (hKne : K.Nonempty) (hK : IsCompact K)
    (hKU : K ⊆ slitOmega) :
    ∃ mK > 0, ∀ z ∈ K, mK ≤ ‖limitRatio z‖ := by
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := hK.exists_isMinOn hKne
    (continuous_norm.comp_continuousOn (differentiableOn_limitRatio.continuousOn.mono hKU))
  exact ⟨‖limitRatio z_min‖, norm_pos_iff.mpr (limitRatio_ne_zero (hKU hz_min_mem)),
    fun z hz ↦ hz_min hz⟩

private lemma tendsto_two_mul_nat_atTop : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

private lemma tendsto_two_mul_sub_one_nat_atTop : Tendsto (fun n : ℕ ↦ 2 * n - 1) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩

private lemma tendsto_two_mul_add_one_nat_atTop : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

/-- **Lemma `\label{lem:ratio-asymptotics}` (part 1)**:
$R_n^\Xi(z) \to -\frac{1}{(\log u(z))^2}$ locally uniformly on $\Omega$
(`article4.tex`, line 1774). -/
theorem tendstoLocallyUniformlyOn_ratioXi :
    TendstoLocallyUniformlyOn ratioXi limitRatio atTop slitOmega := by
  have hB_u : TendstoLocallyUniformlyOn
      (fun (m : ℕ) (z : ℂ) ↦ (1 / (m : ℂ)) *
        ((eulerianBPoly ℂ (m + 1)).eval (uParam z) / (eulerianBPoly ℂ m).eval (uParam z)))
      (fun z ↦ 2 * (1 - uParam z) / (-Complex.log (uParam z))) atTop slitOmega :=
    tendstoLocallyUniformlyOn_comp_uParam tendstoLocallyUniformlyOn_eulerianBPoly_ratio
  have hB1 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / ((2 * n : ℕ) : ℂ)) *
        ((eulerianBPoly ℂ (2 * n + 1)).eval (uParam z) /
          (eulerianBPoly ℂ (2 * n)).eval (uParam z)))
      (fun z ↦ 2 * (1 - uParam z) / (-Complex.log (uParam z))) atTop slitOmega :=
    tendstoLocallyUniformlyOn_comp_atTop hB_u tendsto_two_mul_nat_atTop
  have hB2 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / ((2 * n - 1 : ℕ) : ℂ)) *
        ((eulerianBPoly ℂ ((2 * n - 1) + 1)).eval (uParam z) /
          (eulerianBPoly ℂ (2 * n - 1)).eval (uParam z)))
      (fun z ↦ 2 * (1 - uParam z) / (-Complex.log (uParam z))) atTop slitOmega :=
    tendstoLocallyUniformlyOn_comp_atTop hB_u tendsto_two_mul_sub_one_nat_atTop
  have h_scalar : Tendsto (fun n : ℕ ↦ -(((2 * n - 1 : ℕ) : ℂ) / (16 * (2 * (n : ℂ) + 1))))
      atTop (𝓝 (-(1 / 16 : ℂ))) := by
    have heq : (fun n : ℕ ↦ -(((2 * n - 1 : ℕ) : ℂ) / (16 * (2 * (n : ℂ) + 1)))) =ᶠ[atTop]
        fun n : ℕ ↦ -((2 - 1 / (n : ℂ)) / (16 * (2 + 1 / (n : ℂ)))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (by omega)]
      push_cast; field_simp [hn0]
    refine Tendsto.congr' heq.symm ?_
    have hinv := tendsto_one_div_natCast_complex
    have hnum : Tendsto (fun n : ℕ ↦ (2 : ℂ) - 1 / (n : ℂ)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℂ))).sub hinv
    have hden : Tendsto (fun n : ℕ ↦ (16 : ℂ) * (2 + 1 / (n : ℂ))) atTop (𝓝 32) := by
      have h := ((tendsto_const_nhds (x := (2 : ℂ))).add hinv).const_mul (16 : ℂ)
      norm_num at h ⊢; exact h
    have hdiv := (hnum.div hden (by norm_num)).neg
    convert hdiv using 2; norm_num
  have h_pref_cont : ContinuousOn (fun z : ℂ ↦ (1 + Complex.sqrt z) ^ 2) slitOmega :=
    (continuousOn_const.add differentiableOn_sqrt_slitOmega.continuousOn).pow 2
  have h_lim_cont := continuousOn_limEulerianFactor 2
  have h1 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega continuousOn_const h_pref_cont
    (tendstoLocallyUniformlyOn_const_seq h_scalar)
    (tendstoLocallyUniformlyOn_const_fun (fun z : ℂ ↦ (1 + Complex.sqrt z) ^ 2))
  have h2 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega
    (continuousOn_const.mul h_pref_cont) h_lim_cont h1 hB1
  have h3 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega
    ((continuousOn_const.mul h_pref_cont).mul h_lim_cont) h_lim_cont h2 hB2
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega] at h3 ⊢
  intro K hKU hK
  refine tendstoUniformlyOn_congr_eq (h3 K hKU hK) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn z hz
    have hzΩ := hKU hz
    rw [ratioXi_eq_of_mem_slitOmega hn hzΩ]
    have h2n1 : (2 * n - 1) + 1 = 2 * n := by omega
    rw [h2n1]
    have hB2n_ne : (eulerianBPoly ℂ (2 * n)).eval (uParam z) ≠ 0 :=
      eulerianBPoly_eval_uParam_ne_zero (2 * n) hzΩ
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2n1_ne : ((2 * n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn0, h2n1_ne, hB2n_ne]
  · intro z hz
    have hzΩ := hKU hz
    rw [limitRatio_def]
    have hs1 : Complex.sqrt z + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hzΩ
    have h1s : 1 + Complex.sqrt z ≠ 0 := by rw [add_comm]; exact hs1
    have hlog0 := log_uParam_ne_zero hzΩ
    have h1u : (1 + Complex.sqrt z) * (1 - uParam z) = 2 := by
      rw [one_sub_uParam hzΩ, mul_div_cancel₀ _ h1s]
    calc -(1 / 16 : ℂ) * (1 + Complex.sqrt z) ^ 2 *
          (2 * (1 - uParam z) / (-Complex.log (uParam z))) *
          (2 * (1 - uParam z) / (-Complex.log (uParam z)))
        = -(((1 + Complex.sqrt z) * (1 - uParam z)) ^ 2 / (4 * (Complex.log (uParam z)) ^ 2)) := by
          field_simp [hlog0]; ring
      _ = -(1 / (Complex.log (uParam z)) ^ 2) := by
          rw [h1u]; field_simp [hlog0]; norm_num

/-- **Lemma `\label{lem:ratio-asymptotics}` (part 2)**:
$R_n^\Lambda(z) \to -\frac{1}{(\log u(z))^2}$ locally uniformly on $\Omega$
(`article4.tex`, line 1776). -/
theorem tendstoLocallyUniformlyOn_ratioLambda :
    TendstoLocallyUniformlyOn ratioLambda limitRatio atTop slitOmega := by
  have hA_u : TendstoLocallyUniformlyOn
      (fun (m : ℕ) (z : ℂ) ↦ (1 / (m : ℂ)) *
        ((eulerianAPoly ℂ (m + 1)).eval (uParam z) / (eulerianAPoly ℂ m).eval (uParam z)))
      (fun z ↦ (1 - uParam z) / (-Complex.log (uParam z))) atTop slitOmega :=
    tendstoLocallyUniformlyOn_comp_uParam tendstoLocallyUniformlyOn_eulerianAPoly_ratio
  have hA1 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / ((2 * n + 1 : ℕ) : ℂ)) *
        ((eulerianAPoly ℂ ((2 * n + 1) + 1)).eval (uParam z) /
          (eulerianAPoly ℂ (2 * n + 1)).eval (uParam z)))
      (fun z ↦ 1 * (1 - uParam z) / (-Complex.log (uParam z))) atTop slitOmega := by
    simpa only [one_mul] using
      tendstoLocallyUniformlyOn_comp_atTop hA_u tendsto_two_mul_add_one_nat_atTop
  have hA2 : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / ((2 * n : ℕ) : ℂ)) *
        ((eulerianAPoly ℂ (2 * n + 1)).eval (uParam z) /
          (eulerianAPoly ℂ (2 * n)).eval (uParam z)))
      (fun z ↦ 1 * (1 - uParam z) / (-Complex.log (uParam z))) atTop slitOmega := by
    simpa only [one_mul] using
      tendstoLocallyUniformlyOn_comp_atTop hA_u tendsto_two_mul_nat_atTop
  have h_scalar : Tendsto (fun n : ℕ ↦
      -(((2 ^ (2 * n + 1) - 1 : ℂ) * (2 * (n : ℂ))) /
        ((2 ^ (2 * n + 3) - 1 : ℂ) * (2 * (n : ℂ) + 2)))) atTop (𝓝 (-(1 / 4 : ℂ))) := by
    have hpow2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℂ) ^ (2 * n + 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun m : ℕ ↦ (1 / 2 : ℂ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
      exact h.comp tendsto_two_mul_add_one_nat_atTop
    have hinv := tendsto_one_div_natCast_complex
    have heq : (fun n : ℕ ↦
        -(((2 ^ (2 * n + 1) - 1 : ℂ) * (2 * (n : ℂ))) /
          ((2 ^ (2 * n + 3) - 1 : ℂ) * (2 * (n : ℂ) + 2)))) =ᶠ[atTop]
        fun n : ℕ ↦
          -(((1 - (1 / 2 : ℂ) ^ (2 * n + 1)) * 2) /
            ((4 - (1 / 2 : ℂ) ^ (2 * n + 1)) * (2 + 2 * (1 / (n : ℂ))))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2p : (2 : ℂ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have h2_3 : (2 : ℂ) ^ (2 * n + 3) = (2 : ℂ) ^ (2 * n + 1) * 4 := by
        rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, pow_add]; norm_num
      have hsub1 : (2 : ℂ) ^ (2 * n + 1) - 1 ≠ 0 := by
        exact_mod_cast (sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega))).ne'
      have hsub3 : (2 : ℂ) ^ (2 * n + 3) - 1 ≠ 0 := by
        exact_mod_cast (sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega))).ne'
      have h2n2 : (2 * (n : ℂ) + 2) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2).ne'
      rw [one_div, inv_pow, h2_3]
      field_simp [hn0, h2p, hsub1, hsub3, h2n2]
    refine Tendsto.congr' heq.symm ?_
    have hnum : Tendsto (fun n : ℕ ↦ (1 - (1 / 2 : ℂ) ^ (2 * n + 1)) * 2) atTop (𝓝 2) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow2).mul_const (2 : ℂ)
    have hden : Tendsto (fun n : ℕ ↦
        (4 - (1 / 2 : ℂ) ^ (2 * n + 1)) * (2 + 2 * (1 / (n : ℂ)))) atTop (𝓝 8) := by
      have h := ((tendsto_const_nhds (x := (4 : ℂ))).sub hpow2).mul
        ((tendsto_const_nhds (x := (2 : ℂ))).add (hinv.const_mul (2 : ℂ)))
      norm_num at h ⊢; exact h
    have hdiv := (hnum.div hden (by norm_num)).neg
    convert hdiv using 2; norm_num
  have h_pref_cont : ContinuousOn (fun z : ℂ ↦ (1 + Complex.sqrt z) ^ 2) slitOmega :=
    (continuousOn_const.add differentiableOn_sqrt_slitOmega.continuousOn).pow 2
  have h_lim_cont := continuousOn_limEulerianFactor 1
  have h1 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega continuousOn_const h_pref_cont
    (tendstoLocallyUniformlyOn_const_seq h_scalar)
    (tendstoLocallyUniformlyOn_const_fun (fun z : ℂ ↦ (1 + Complex.sqrt z) ^ 2))
  have h2 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega
    (continuousOn_const.mul h_pref_cont) h_lim_cont h1 hA1
  have h3 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega
    ((continuousOn_const.mul h_pref_cont).mul h_lim_cont) h_lim_cont h2 hA2
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega] at h3 ⊢
  intro K hKU hK
  refine tendstoUniformlyOn_congr_eq (h3 K hKU hK) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn z hz
    have hzΩ := hKU hz
    rw [ratioLambda_eq_of_mem_slitOmega hn hzΩ]
    have h2n2 : (2 * n + 1) + 1 = 2 * n + 2 := by omega
    rw [h2n2]
    have hA2n1_ne : (eulerianAPoly ℂ (2 * n + 1)).eval (uParam z) ≠ 0 :=
      eulerianAPoly_eval_uParam_ne_zero (2 * n + 1) hzΩ
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2n1_ne : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn0, h2n1_ne, hA2n1_ne]
  · intro z hz
    have hzΩ := hKU hz
    rw [limitRatio_def]
    have hs1 : Complex.sqrt z + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hzΩ
    have h1s : 1 + Complex.sqrt z ≠ 0 := by rw [add_comm]; exact hs1
    have hlog0 := log_uParam_ne_zero hzΩ
    have h1u : (1 + Complex.sqrt z) * (1 - uParam z) = 2 := by
      rw [one_sub_uParam hzΩ, mul_div_cancel₀ _ h1s]
    calc -(1 / 4 : ℂ) * (1 + Complex.sqrt z) ^ 2 *
          (1 * (1 - uParam z) / (-Complex.log (uParam z))) *
          (1 * (1 - uParam z) / (-Complex.log (uParam z)))
        = -(((1 + Complex.sqrt z) * (1 - uParam z)) ^ 2 / (4 * (Complex.log (uParam z)) ^ 2)) := by
          field_simp [hlog0]
      _ = -(1 / (Complex.log (uParam z)) ^ 2) := by
          rw [h1u]; field_simp [hlog0]; norm_num

private lemma differentiableOn_ratioXi (n : ℕ) (hn : 1 ≤ n) :
    DifferentiableOn ℂ (ratioXi n) slitOmega := fun _ hz ↦
  (((xiTilde (n + 1)).map (algebraMap ℝ ℂ)).differentiableAt.div
    ((xiTilde n).map (algebraMap ℝ ℂ)).differentiableAt
    (eval_map_ne_zero_of_allRootsInIoo (allRootsInIoo_xiTilde hn) hz)).differentiableWithinAt

private lemma differentiableOn_ratioLambda (n : ℕ) (hn : 1 ≤ n) :
    DifferentiableOn ℂ (ratioLambda n) slitOmega := fun _ hz ↦
  (((lambdaTilde (n + 1)).map (algebraMap ℝ ℂ)).differentiableAt.div
    ((lambdaTilde n).map (algebraMap ℝ ℂ)).differentiableAt
    (eval_map_ne_zero_of_allRootsInIoo (allRootsInIoo_lambdaTilde hn) hz)).differentiableWithinAt

private lemma tendsto_pos_mul_atTop {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) : Tendsto (fun n : ℕ ↦ c * f n) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop] at hf ⊢
  intro b
  obtain ⟨N, hN⟩ := hf (b / c)
  exact ⟨N, fun n hn ↦ by nlinarith [hN n hn, div_mul_cancel₀ b hc.ne']⟩

private lemma tendsto_atTop_mul_atTop_real {f g : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n : ℕ ↦ f n * g n) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop] at hf hg ⊢
  intro b
  obtain ⟨N₁, hN₁⟩ := hf (max b 1)
  obtain ⟨N₂, hN₂⟩ := hg 1
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : max b 1 ≤ f n := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 : 1 ≤ g n := hN₂ n (le_trans (le_max_right _ _) hn)
  have hfn_pos : 0 < f n := lt_of_lt_of_le one_pos (le_trans (le_max_right b 1) h1)
  calc b ≤ max b 1 := le_max_left _ _
    _ ≤ f n := h1
    _ = f n * 1 := (mul_one _).symm
    _ ≤ f n * g n := mul_le_mul_of_nonneg_left h2 hfn_pos.le

private lemma tendsto_abs_alphaXi {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ |alphaXi n c|) atTop atTop := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have heq : (fun n : ℕ ↦ |alphaXi n c|) =
      fun n : ℕ ↦ (4 / 3 * |c|) * ((n : ℝ) * (2 * (n : ℝ) + 1)) := by
    ext n
    rw [alphaXi_def, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num),
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_pos (by positivity), abs_of_pos (by norm_num)]
    ring
  rw [heq]
  exact tendsto_pos_mul_atTop (by positivity)
    (tendsto_atTop_mul_atTop_real tendsto_natCast_atTop_atTop
      ((tendsto_pos_mul_atTop two_pos tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds))

private lemma tendsto_abs_alphaLambda {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ |alphaLambda n c|) atTop atTop := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have h_lb : ∀ n : ℕ, (1 / 3 * |c|) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) ≤
      |alphaLambda n c| := fun n ↦ by
    have h1 : (0 : ℝ) < 2 ^ (2 * n + 1) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    have h2 : (0 : ℝ) < 2 ^ (2 * n + 3) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    have h4 : 4 * ((2 : ℝ) ^ (2 * n + 1) - 1) ≤ (2 : ℝ) ^ (2 * n + 3) - 1 := by
      have hpow : (2 : ℝ) ^ (2 * n + 3) = (2 : ℝ) ^ (2 * n + 1) * 4 := by
        rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, pow_add]; norm_num
      linarith
    rw [alphaLambda_def]
    simp only [abs_mul, abs_div, abs_of_pos h1, abs_of_pos h2,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    have hratio_ge : (1 / 3 : ℝ) ≤
        (2 ^ (2 * n + 3) - 1 : ℝ) / (12 * (2 ^ (2 * n + 1) - 1 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc (1 / 3 * |c|) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2))
        = (1 / 3 : ℝ) * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * |c|) := by ring
      _ ≤ ((2 ^ (2 * n + 3) - 1 : ℝ) / (12 * (2 ^ (2 * n + 1) - 1 : ℝ))) *
            ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * |c|) :=
          mul_le_mul_of_nonneg_right hratio_ge (by positivity)
      _ = ((2 ^ (2 * n + 3) - 1 : ℝ) * (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) /
            (12 * (2 ^ (2 * n + 1) - 1 : ℝ)) * |c| := by ring
  refine tendsto_atTop_mono h_lb (tendsto_pos_mul_atTop (by positivity)
    (tendsto_atTop_mul_atTop_real
      ((tendsto_pos_mul_atTop two_pos tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
      ((tendsto_pos_mul_atTop two_pos tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)))

private lemma tendstoLocallyUniformlyOn_correction_aux
    (Rseq : ℕ → ℂ → ℂ) (α : ℕ → ℝ) (β : ℝ)
    (hR_diff : ∀ n ≥ 2, DifferentiableOn ℂ (Rseq n) slitOmega)
    (hR_lim : TendstoLocallyUniformlyOn Rseq limitRatio atTop slitOmega)
    (hα_lim : Tendsto (fun n : ℕ ↦ |α n|) atTop atTop) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / (n : ℂ)) * (((α n : ℂ) * deriv (Rseq n) z) /
        ((α n : ℂ) * Rseq n z + (β : ℂ))))
      (fun _ : ℂ ↦ 0) atTop slitOmega := by
  have hderiv_lim : TendstoLocallyUniformlyOn (fun n ↦ deriv (Rseq n)) (deriv limitRatio)
      atTop slitOmega :=
    hR_lim.deriv (eventually_atTop.mpr ⟨2, hR_diff⟩) isOpen_slitOmega
  have hderiv_cont : ContinuousOn (deriv limitRatio) slitOmega :=
    (differentiableOn_limitRatio.deriv isOpen_slitOmega).continuousOn
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨mK, hmK_pos, hmK_le⟩ := exists_pos_min_norm_limitRatio hKne hK hKU
  obtain ⟨z_max, _, hz_max⟩ := hK.exists_isMaxOn hKne
    (continuous_norm.comp_continuousOn (hderiv_cont.mono hKU))
  set MK : ℝ := ‖deriv limitRatio z_max‖ + 1
  have hMK_pos : 0 < MK := by positivity
  have hR_unif :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega).mp hR_lim K hKU hK
  have hd_unif :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega).mp hderiv_lim K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hR_unif hd_unif ⊢
  intro ε hε
  have hN1 := hR_unif (mK / 2) (half_pos hmK_pos)
  have hN2 := hd_unif 1 one_pos
  have hN3 := hα_lim.eventually (eventually_gt_atTop (4 * |β| / mK))
  have hN3' := hα_lim.eventually (eventually_gt_atTop 0)
  have hN4 : ∀ᶠ n : ℕ in atTop, (4 * MK / mK) * (n : ℝ)⁻¹ < ε := by
    have ht : Tendsto (fun n : ℕ ↦ (4 * MK / mK) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (4 * MK / mK)
    exact ht.eventually (eventually_lt_nhds hε)
  filter_upwards [hN1, hN2, hN3, hN3', hN4, eventually_ge_atTop 1] with
    n hn1 hn2 hn3 hn3' hn4 hn_pos z hz
  rw [dist_eq_norm, zero_sub, norm_neg]
  have hRn_lb : mK / 2 ≤ ‖Rseq n z‖ := by
    have h1 := norm_sub_norm_le (limitRatio z) (Rseq n z)
    have h2 := hn1 z hz
    rw [dist_eq_norm] at h2
    linarith [hmK_le z hz]
  have hd_ub : ‖deriv (Rseq n) z‖ ≤ MK := by
    have h1 := norm_sub_norm_le (deriv (Rseq n) z) (deriv limitRatio z)
    have h2 := hn2 z hz
    rw [dist_eq_norm, norm_sub_rev] at h2
    have hdz : ‖deriv limitRatio z‖ ≤ ‖deriv limitRatio z_max‖ := hz_max hz
    dsimp [MK] at *; linarith
  have hα_pos : 0 < |α n| := hn3'
  have hβα : |β| / |α n| ≤ mK / 4 := by
    rw [div_le_iff₀ hα_pos]
    have hmul : 4 * |β| < |α n| * mK := (div_lt_iff₀ hmK_pos).mp hn3
    linarith
  have hden_lb : |α n| * (mK / 4) ≤ ‖(α n : ℂ) * Rseq n z + (β : ℂ)‖ := by
    have h1 := norm_sub_norm_le ((α n : ℂ) * Rseq n z) (-(β : ℂ))
    have hsub : (α n : ℂ) * Rseq n z - -(β : ℂ) = (α n : ℂ) * Rseq n z + (β : ℂ) := by ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at h1
    have h2 : |α n| * (mK / 2) - |β| ≤ ‖(α n : ℂ) * Rseq n z + (β : ℂ)‖ := by
      have hm : |α n| * (mK / 2) ≤ |α n| * ‖Rseq n z‖ :=
        mul_le_mul_of_nonneg_left hRn_lb hα_pos.le
      linarith
    have h3 : |β| ≤ |α n| * (mK / 4) := by
      have h := mul_le_mul_of_nonneg_left hβα hα_pos.le
      rwa [mul_div_cancel₀ _ hα_pos.ne'] at h
    linarith
  rw [one_div, norm_mul, norm_inv, Complex.norm_natCast, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (n : ℝ)⁻¹ * (|α n| * ‖deriv (Rseq n) z‖ / ‖(α n : ℂ) * Rseq n z + (β : ℂ)‖)
      ≤ (n : ℝ)⁻¹ * (|α n| * MK / (|α n| * (mK / 4))) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_real_pos.le)
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hd_ub hα_pos.le)
          (mul_pos hα_pos (by positivity)) hden_lb
    _ = (4 * MK / mK) * (n : ℝ)⁻¹ := by
        field_simp [hα_pos.ne', hmK_pos.ne', hn_real_pos.ne']
    _ < ε := hn4

/-- **Lemma `\label{lem:correction-term-vanishes}` (part 1)**:
For $c \neq 0$,
$\frac{1}{n}\frac{\alpha_n^\Xi (R_n^\Xi)'(z)}{\alpha_n^\Xi R_n^\Xi(z) + \beta^\Xi} \to 0$
locally uniformly on $\Omega$ (`article4.tex`, line 1976). -/
theorem tendstoLocallyUniformlyOn_correctionXi {c : ℝ} (d : ℝ) (hc : c ≠ 0) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / (n : ℂ)) * (((alphaXi n c : ℂ) * deriv (ratioXi n) z) /
        ((alphaXi n c : ℂ) * ratioXi n z + (betaXi c d : ℂ))))
      (fun _ : ℂ ↦ 0) atTop slitOmega :=
  tendstoLocallyUniformlyOn_correction_aux ratioXi (fun n ↦ alphaXi n c) (betaXi c d)
    (fun n hn ↦ differentiableOn_ratioXi n (by omega)) tendstoLocallyUniformlyOn_ratioXi
    (tendsto_abs_alphaXi hc)

/-- **Lemma `\label{lem:correction-term-vanishes}` (part 2)**:
For $c \neq 0$,
$\frac{1}{n}\frac{\alpha_n^\Lambda (R_n^\Lambda)'(z)}{\alpha_n^\Lambda R_n^\Lambda(z) +
\beta^\Lambda} \to 0$ locally uniformly on $\Omega$ (`article4.tex`, line 1981). -/
theorem tendstoLocallyUniformlyOn_correctionLambda {c : ℝ} (d : ℝ) (hc : c ≠ 0) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / (n : ℂ)) * (((alphaLambda n c : ℂ) * deriv (ratioLambda n) z) /
        ((alphaLambda n c : ℂ) * ratioLambda n z + (betaLambda c d : ℂ))))
      (fun _ : ℂ ↦ 0) atTop slitOmega :=
  tendstoLocallyUniformlyOn_correction_aux ratioLambda (fun n ↦ alphaLambda n c)
    (betaLambda c d) (fun n hn ↦ differentiableOn_ratioLambda n (by omega))
    tendstoLocallyUniformlyOn_ratioLambda (tendsto_abs_alphaLambda hc)

end RatioAndCorrection

/-! ### Section 9, Theorem `\label{thm:log-derivative-general-sequences}` -/

section LogDerivativeAsymptotics

/-- Limiting normalized logarithmic derivative on $\Omega$ (`article4.tex`, line 2095):
$$
s_\infty(z) := \frac{1}{\sqrt{z}(1 + \sqrt{z})} + \frac{1}{\sqrt{z}(1 - \sqrt{z})}
\left(u(z) + \frac{1 - u(z)}{\log u(z)}\right).
$$ -/
noncomputable def limitLogDeriv (z : ℂ) : ℂ :=
  1 / (Complex.sqrt z * (1 + Complex.sqrt z)) +
    (1 / (Complex.sqrt z * (1 - Complex.sqrt z))) *
      (uParam z + (1 - uParam z) / Complex.log (uParam z))

theorem limitLogDeriv_def (z : ℂ) :
    limitLogDeriv z =
      1 / (Complex.sqrt z * (1 + Complex.sqrt z)) +
        (1 / (Complex.sqrt z * (1 - Complex.sqrt z))) *
          (uParam z + (1 - uParam z) / Complex.log (uParam z)) := rfl

/-- Simplified closed form $s_\infty(z) = \frac{2}{\sqrt{z}(1 - z)\log u(z)}$ on $\Omega$. -/
theorem limitLogDeriv_eq {z : ℂ} (hz : z ∈ slitOmega) :
    limitLogDeriv z = 2 / (Complex.sqrt z * (1 - z) * Complex.log (uParam z)) := by
  set s := Complex.sqrt z
  set L := Complex.log (uParam z)
  have hs0 : s ≠ 0 := sqrt_ne_zero_of_mem_slitOmega hz
  have hs_add : s + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have hs1p : 1 + s ≠ 0 := by rw [add_comm]; exact hs_add
  have hs1m : 1 - s ≠ 0 := by
    intro h0
    have h1 : s = 1 := (sub_eq_zero.mp h0).symm
    have hsq : z = 1 := by rw [← Complex.sq_sqrt z]; change s ^ 2 = 1; rw [h1, one_pow]
    exact hz 1 le_rfl hsq
  have hL0 : L ≠ 0 := log_uParam_ne_zero hz
  have hzs : z = s ^ 2 := (Complex.sq_sqrt z).symm
  have hz1 : 1 - z = 1 - s ^ 2 := by rw [hzs]
  have h1s2 : 1 - s ^ 2 ≠ 0 := by rw [← hz1]; exact sub_ne_zero.mpr (hz 1 le_rfl).symm
  rw [limitLogDeriv_def]
  change 1 / (s * (1 + s)) + (1 / (s * (1 - s))) * (uParam z + (1 - uParam z) / L) =
    2 / (s * (1 - z) * L)
  rw [uParam_def, hz1]
  change 1 / (s * (1 + s)) +
      (1 / (s * (1 - s))) * ((s - 1) / (s + 1) + (1 - (s - 1) / (s + 1)) / L) =
    2 / (s * (1 - s ^ 2) * L)
  field_simp [hs0, hs1p, hs1m, hs_add, hL0, h1s2]
  ring

theorem differentiableOn_limitLogDeriv : DifferentiableOn ℂ limitLogDeriv slitOmega := by
  intro z hz
  have hs0 := sqrt_ne_zero_of_mem_slitOmega hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (hz 1 le_rfl).symm
  have hlog0 := log_uParam_ne_zero hz
  have hds : DifferentiableAt ℂ Complex.sqrt z :=
    DifferentiableOn.differentiableAt differentiableOn_sqrt_slitOmega (isOpen_slitOmega.mem_nhds hz)
  have hdu : DifferentiableAt ℂ uParam z :=
    DifferentiableOn.differentiableAt differentiableOn_uParam (isOpen_slitOmega.mem_nhds hz)
  have hdlog : DifferentiableAt ℂ (fun w ↦ Complex.log (uParam w)) z :=
    (Complex.hasDerivAt_log (uParam_mem_slitPlane hz)).differentiableAt.comp z hdu
  have hd_quot : DifferentiableAt ℂ
      (fun w ↦ (2 : ℂ) / (Complex.sqrt w * (1 - w) * Complex.log (uParam w))) z :=
    (differentiableAt_const (2 : ℂ)).div
      ((hds.mul ((differentiableAt_id).const_sub 1)).mul hdlog)
      (mul_ne_zero (mul_ne_zero hs0 h1z) hlog0)
  refine hd_quot.differentiableWithinAt.congr_of_eventuallyEq ?_ (limitLogDeriv_eq hz)
  filter_upwards [nhdsWithin_le_nhds (isOpen_slitOmega.mem_nhds hz)] with w hw
  exact limitLogDeriv_eq hw

private lemma logDeriv_xiTilde_eq {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ slitOmega) :
    logDeriv (fun w : ℂ ↦ ((xiTilde n).map (algebraMap ℝ ℂ)).eval w) z =
      ((2 * n - 1 : ℕ) : ℂ) * (1 / (2 * Complex.sqrt z * (1 + Complex.sqrt z))) -
        (1 / (2 * z)) +
        (1 / (Complex.sqrt z * (1 + Complex.sqrt z) ^ 2)) *
          logDeriv (fun w : ℂ ↦ (eulerianBPoly ℂ (2 * n - 1)).eval w) (uParam z) := by
  have hs0 := sqrt_ne_zero_of_mem_slitOmega hz
  have hz0 : z ≠ 0 := fun h0 ↦ hz 0 zero_le_one (by simpa using h0)
  have hs1 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have h1s : 1 + Complex.sqrt z ≠ 0 := by rw [add_comm]; exact hs1
  have hB0 := eulerianBPoly_eval_uParam_ne_zero (2 * n - 1) hz
  set C₀ : ℂ := (-1 : ℂ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℂ))
  have hC0 : C₀ ≠ 0 := by
    dsimp [C₀]
    refine div_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))
  have hev : (fun w : ℂ ↦ ((xiTilde n).map (algebraMap ℝ ℂ)).eval w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ C₀ * (((1 + Complex.sqrt w) ^ (2 * n - 1) / Complex.sqrt w) *
        (eulerianBPoly ℂ (2 * n - 1)).eval (uParam w)) := by
    filter_upwards [isOpen_slitOmega.mem_nhds hz] with w hw
    have hw_sq := eval_sq_xiTilde hn (sqrt_ne_zero_of_mem_slitOmega hw)
      (sqrt_add_one_ne_zero_of_mem_slitOmega hw)
    rw [Complex.sq_sqrt w] at hw_sq
    rw [hw_sq, uParam_def, uMobius_def]
    dsimp only [C₀]
    ring
  have hds : DifferentiableAt ℂ Complex.sqrt z :=
    DifferentiableOn.differentiableAt differentiableOn_sqrt_slitOmega (isOpen_slitOmega.mem_nhds hz)
  have hd1s : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + Complex.sqrt w) z := hds.const_add 1
  have hdpow : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + Complex.sqrt w) ^ (2 * n - 1)) z :=
    hd1s.pow (2 * n - 1)
  have hdu : DifferentiableAt ℂ uParam z :=
    DifferentiableOn.differentiableAt differentiableOn_uParam (isOpen_slitOmega.mem_nhds hz)
  have hdB : DifferentiableAt ℂ (fun w : ℂ ↦ (eulerianBPoly ℂ (2 * n - 1)).eval (uParam w)) z :=
    (eulerianBPoly ℂ (2 * n - 1)).differentiableAt.comp z hdu
  have hmul_ld := logDeriv_fun_mul
    (f := fun w : ℂ ↦ (1 + Complex.sqrt w) ^ (2 * n - 1) / Complex.sqrt w)
    (g := fun w : ℂ ↦ (eulerianBPoly ℂ (2 * n - 1)).eval (uParam w)) z
    (div_ne_zero (pow_ne_zero _ h1s) hs0) hB0 (hdpow.div hds hs0) hdB
  have hdiv_ld := logDeriv_fun_div
    (f := fun w : ℂ ↦ (1 + Complex.sqrt w) ^ (2 * n - 1)) (g := Complex.sqrt) z
    (pow_ne_zero _ h1s) hs0 hdpow hds
  have hpow_ld := logDeriv_fun_pow hd1s (2 * n - 1)
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul _ _ hC0, hmul_ld, hdiv_ld, hpow_ld]
  have hld_1s : logDeriv (fun w : ℂ ↦ 1 + Complex.sqrt w) z =
      1 / (2 * Complex.sqrt z * (1 + Complex.sqrt z)) := by
    rw [logDeriv_apply]
    have hd : deriv (fun w : ℂ ↦ 1 + Complex.sqrt w) z = 1 / (2 * Complex.sqrt z) := by
      have h := ((DifferentiableOn.differentiableAt differentiableOn_sqrt_slitOmega
        (isOpen_slitOmega.mem_nhds hz)).hasDerivAt.const_add (1 : ℂ)).deriv
      rw [h, deriv_sqrt_slitOmega hz]
    rw [hd]; field_simp [hs0, h1s]
  have hld_s : logDeriv Complex.sqrt z = 1 / (2 * z) := by
    rw [logDeriv_apply, deriv_sqrt_slitOmega hz]
    field_simp [hs0, hz0]
    exact (Complex.sq_sqrt z).symm
  have hld_B : logDeriv (fun w : ℂ ↦ (eulerianBPoly ℂ (2 * n - 1)).eval (uParam w)) z =
      (1 / (Complex.sqrt z * (1 + Complex.sqrt z) ^ 2)) *
        logDeriv (fun w : ℂ ↦ (eulerianBPoly ℂ (2 * n - 1)).eval w) (uParam z) := by
    have hcomp := logDeriv_fun_comp (f := fun w : ℂ ↦ (eulerianBPoly ℂ (2 * n - 1)).eval w)
      (g := uParam) (x := z) (eulerianBPoly ℂ (2 * n - 1)).differentiableAt hdu
    rw [hcomp, deriv_uParam hz, mul_comm]
  rw [hld_1s, hld_s, hld_B]

private lemma logDeriv_lambdaTilde_eq {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ slitOmega) :
    logDeriv (fun w : ℂ ↦ ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval w) z =
      ((2 * n - 1 : ℕ) : ℂ) * (1 / (2 * Complex.sqrt z * (1 + Complex.sqrt z))) -
        (1 / (2 * z)) +
        (1 / (Complex.sqrt z * (1 + Complex.sqrt z) ^ 2)) *
          logDeriv (fun w : ℂ ↦ (eulerianAPoly ℂ (2 * n)).eval w) (uParam z) := by
  have hs0 := sqrt_ne_zero_of_mem_slitOmega hz
  have hz0 : z ≠ 0 := fun h0 ↦ hz 0 zero_le_one (by simpa using h0)
  have hs1 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have h1s : 1 + Complex.sqrt z ≠ 0 := by rw [add_comm]; exact hs1
  have hA0 := eulerianAPoly_eval_uParam_ne_zero (2 * n) hz
  set C₀ : ℂ := (-1 : ℂ) ^ (n + 1) / ((2 ^ (2 * n + 1) - 1 : ℂ) * ((2 * n).factorial : ℂ))
  have h2p : (2 : ℂ) ^ (2 * n + 1) - 1 ≠ 0 := by
    have hpos : (0 : ℝ) < 2 ^ (2 * n + 1) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    exact_mod_cast hpos.ne'
  have hC0 : C₀ ≠ 0 := by
    dsimp [C₀]
    refine div_ne_zero (pow_ne_zero _ (by norm_num))
      (mul_ne_zero h2p (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))
  have hev : (fun w : ℂ ↦ ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ C₀ * (((1 + Complex.sqrt w) ^ (2 * n - 1) / Complex.sqrt w) *
        (eulerianAPoly ℂ (2 * n)).eval (uParam w)) := by
    filter_upwards [isOpen_slitOmega.mem_nhds hz] with w hw
    have hw_sq := eval_sq_lambdaTilde hn (sqrt_ne_zero_of_mem_slitOmega hw)
      (sqrt_add_one_ne_zero_of_mem_slitOmega hw)
    rw [Complex.sq_sqrt w] at hw_sq
    rw [hw_sq, uParam_def, uMobius_def]
    dsimp only [C₀]
    ring
  have hds : DifferentiableAt ℂ Complex.sqrt z :=
    DifferentiableOn.differentiableAt differentiableOn_sqrt_slitOmega (isOpen_slitOmega.mem_nhds hz)
  have hd1s : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + Complex.sqrt w) z := hds.const_add 1
  have hdpow : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + Complex.sqrt w) ^ (2 * n - 1)) z :=
    hd1s.pow (2 * n - 1)
  have hdu : DifferentiableAt ℂ uParam z :=
    DifferentiableOn.differentiableAt differentiableOn_uParam (isOpen_slitOmega.mem_nhds hz)
  have hdA : DifferentiableAt ℂ (fun w : ℂ ↦ (eulerianAPoly ℂ (2 * n)).eval (uParam w)) z :=
    (eulerianAPoly ℂ (2 * n)).differentiableAt.comp z hdu
  have hmul_ld := logDeriv_fun_mul
    (f := fun w : ℂ ↦ (1 + Complex.sqrt w) ^ (2 * n - 1) / Complex.sqrt w)
    (g := fun w : ℂ ↦ (eulerianAPoly ℂ (2 * n)).eval (uParam w)) z
    (div_ne_zero (pow_ne_zero _ h1s) hs0) hA0 (hdpow.div hds hs0) hdA
  have hdiv_ld := logDeriv_fun_div
    (f := fun w : ℂ ↦ (1 + Complex.sqrt w) ^ (2 * n - 1)) (g := Complex.sqrt) z
    (pow_ne_zero _ h1s) hs0 hdpow hds
  have hpow_ld := logDeriv_fun_pow hd1s (2 * n - 1)
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul _ _ hC0, hmul_ld, hdiv_ld, hpow_ld]
  have hld_1s : logDeriv (fun w : ℂ ↦ 1 + Complex.sqrt w) z =
      1 / (2 * Complex.sqrt z * (1 + Complex.sqrt z)) := by
    rw [logDeriv_apply]
    have hd : deriv (fun w : ℂ ↦ 1 + Complex.sqrt w) z = 1 / (2 * Complex.sqrt z) := by
      have h := ((DifferentiableOn.differentiableAt differentiableOn_sqrt_slitOmega
        (isOpen_slitOmega.mem_nhds hz)).hasDerivAt.const_add (1 : ℂ)).deriv
      rw [h, deriv_sqrt_slitOmega hz]
    rw [hd]; field_simp [hs0, h1s]
  have hld_s : logDeriv Complex.sqrt z = 1 / (2 * z) := by
    rw [logDeriv_apply, deriv_sqrt_slitOmega hz]
    field_simp [hs0, hz0]
    exact (Complex.sq_sqrt z).symm
  have hld_A : logDeriv (fun w : ℂ ↦ (eulerianAPoly ℂ (2 * n)).eval (uParam w)) z =
      (1 / (Complex.sqrt z * (1 + Complex.sqrt z) ^ 2)) *
        logDeriv (fun w : ℂ ↦ (eulerianAPoly ℂ (2 * n)).eval w) (uParam z) := by
    have hcomp := logDeriv_fun_comp (f := fun w : ℂ ↦ (eulerianAPoly ℂ (2 * n)).eval w)
      (g := uParam) (x := z) (eulerianAPoly ℂ (2 * n)).differentiableAt hdu
    rw [hcomp, deriv_uParam hz, mul_comm]
  rw [hld_1s, hld_s, hld_A]

private lemma limitLogDeriv_from_eulerian_logDeriv {z : ℂ} (hz : z ∈ slitOmega) :
    2 * (1 / (2 * Complex.sqrt z * (1 + Complex.sqrt z))) +
      (1 / (Complex.sqrt z * (1 + Complex.sqrt z) ^ 2)) *
        (2 * (-(1 / (1 - uParam z)) - 1 / (uParam z * Complex.log (uParam z)))) =
      limitLogDeriv z := by
  set s := Complex.sqrt z
  set L := Complex.log (uParam z)
  have hs0 : s ≠ 0 := sqrt_ne_zero_of_mem_slitOmega hz
  have hs_add : s + 1 ≠ 0 := sqrt_add_one_ne_zero_of_mem_slitOmega hz
  have h1s : 1 + s ≠ 0 := by rw [add_comm]; exact hs_add
  have hs1m : 1 - s ≠ 0 := by
    intro h0
    have h1 : s = 1 := (sub_eq_zero.mp h0).symm
    have hsq : z = 1 := by rw [← Complex.sq_sqrt z]; change s ^ 2 = 1; rw [h1, one_pow]
    exact hz 1 le_rfl hsq
  have hL0 : L ≠ 0 := log_uParam_ne_zero hz
  have hzs : z = s ^ 2 := (Complex.sq_sqrt z).symm
  have hz1 : 1 - z = 1 - s ^ 2 := by rw [hzs]
  have h1s2 : 1 - s ^ 2 ≠ 0 := by rw [← hz1]; exact sub_ne_zero.mpr (hz 1 le_rfl).symm
  rw [limitLogDeriv_eq hz]
  change 2 * (1 / (2 * s * (1 + s))) +
      (1 / (s * (1 + s) ^ 2)) * (2 * (-(1 / (1 - uParam z)) - 1 / (uParam z * L))) =
    2 / (s * (1 - z) * L)
  rw [uParam_def, hz1]
  change 2 * (1 / (2 * s * (1 + s))) +
      (1 / (s * (1 + s) ^ 2)) *
        (2 * (-(1 / (1 - (s - 1) / (s + 1))) - 1 / (((s - 1) / (s + 1)) * L))) =
    2 / (s * (1 - s ^ 2) * L)
  have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hs1m (by rw [h, sub_self])
  field_simp [hs0, hs_add, h1s, hs1m, hsub1, hL0, h1s2]
  ring

private lemma continuousOn_sqrt_terms_slitOmega :
    ContinuousOn (fun z : ℂ ↦ 1 / (2 * Complex.sqrt z * (1 + Complex.sqrt z))) slitOmega ∧
    ContinuousOn (fun z : ℂ ↦ 1 / (2 * z)) slitOmega ∧
    ContinuousOn (fun z : ℂ ↦ 1 / (Complex.sqrt z * (1 + Complex.sqrt z) ^ 2)) slitOmega ∧
    ContinuousOn
      (fun z : ℂ ↦ -(1 / (1 - uParam z)) - 1 / (uParam z * Complex.log (uParam z))) slitOmega := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.div
      ((continuousOn_const.mul differentiableOn_sqrt_slitOmega.continuousOn).mul
        (continuousOn_const.add differentiableOn_sqrt_slitOmega.continuousOn))
      fun z hz ↦ mul_ne_zero (mul_ne_zero two_ne_zero (sqrt_ne_zero_of_mem_slitOmega hz))
        (by rw [add_comm]; exact sqrt_add_one_ne_zero_of_mem_slitOmega hz)
  · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun z hz ↦ mul_ne_zero two_ne_zero (fun h0 ↦ hz 0 zero_le_one (by simpa using h0))
  · exact continuousOn_const.div
      (differentiableOn_sqrt_slitOmega.continuousOn.mul
        ((continuousOn_const.add differentiableOn_sqrt_slitOmega.continuousOn).pow 2))
      fun z hz ↦ mul_ne_zero (sqrt_ne_zero_of_mem_slitOmega hz)
        (pow_ne_zero 2 (by rw [add_comm]; exact sqrt_add_one_ne_zero_of_mem_slitOmega hz))
  · refine (continuousOn_const.div (continuousOn_const.sub differentiableOn_uParam.continuousOn)
      fun z hz ↦ sub_ne_zero.mpr fun h1 ↦ by
        have hlt := norm_uParam_lt_one hz
        rw [← h1, norm_one] at hlt
        exact lt_irrefl 1 hlt).neg.sub ?_
    exact continuousOn_const.div
      (differentiableOn_uParam.continuousOn.mul
        (ContinuousOn.clog differentiableOn_uParam.continuousOn
          fun _ hz ↦ uParam_mem_slitPlane hz))
      fun z hz ↦ mul_ne_zero (uParam_ne_zero hz) (log_uParam_ne_zero hz)

private lemma tendsto_two_sub_one_div_natCast :
    Tendsto (fun n : ℕ ↦ ((2 * n - 1 : ℕ) : ℂ) / (n : ℂ)) atTop (𝓝 2) := by
  have heq : (fun n : ℕ ↦ ((2 * n - 1 : ℕ) : ℂ) / (n : ℂ)) =ᶠ[atTop]
      fun n : ℕ ↦ (2 : ℂ) - 1 / (n : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega)]
    push_cast; field_simp [hn0]
  refine Tendsto.congr' heq.symm ?_
  simpa using (tendsto_const_nhds (x := (2 : ℂ))).sub tendsto_one_div_natCast_complex

private lemma tendsto_neg_one_div_natCast :
    Tendsto (fun n : ℕ ↦ -(1 / (n : ℂ))) atTop (𝓝 0) := by
  simpa using tendsto_one_div_natCast_complex.neg

/-- Normalized logarithmic derivative asymptotic for $\widetilde{\Xi}_n$ on $\Omega$
(`arXiv:2602.16761` Lemma 16.1, cited at `article4.tex`, line 2151):
$\frac{1}{n} \frac{\widetilde{\Xi}_n'(z)}{\widetilde{\Xi}_n(z)} \to s_\infty(z)$ locally uniformly
on $\Omega$. -/
theorem tendstoLocallyUniformlyOn_logDeriv_xiTilde :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / (n : ℂ)) *
        logDeriv (fun w : ℂ ↦ ((xiTilde n).map (algebraMap ℝ ℂ)).eval w) z)
      limitLogDeriv atTop slitOmega := by
  have hB_u :=
    tendstoLocallyUniformlyOn_comp_uParam tendstoLocallyUniformlyOn_eulerianBPoly_logDeriv
  have hB_sub : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / ((2 * n - 1 : ℕ) : ℂ)) *
        logDeriv (fun w : ℂ ↦ (eulerianBPoly ℂ (2 * n - 1)).eval w) (uParam z))
      (fun z ↦ -(1 / (1 - uParam z)) - 1 / (uParam z * Complex.log (uParam z)))
      atTop slitOmega :=
    tendstoLocallyUniformlyOn_comp_atTop hB_u tendsto_two_mul_sub_one_nat_atTop
  obtain ⟨hf1_cont, hf2_cont, hf3_cont, hf4_cont⟩ := continuousOn_sqrt_terms_slitOmega
  have ht1 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega continuousOn_const hf1_cont
    (tendstoLocallyUniformlyOn_const_seq tendsto_two_sub_one_div_natCast)
    (tendstoLocallyUniformlyOn_const_fun _)
  have ht2 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega continuousOn_const hf2_cont
    (tendstoLocallyUniformlyOn_const_seq tendsto_neg_one_div_natCast)
    (tendstoLocallyUniformlyOn_const_fun _)
  have ht3a := tendstoLocallyUniformlyOn_mul isOpen_slitOmega continuousOn_const hf3_cont
    (tendstoLocallyUniformlyOn_const_seq tendsto_two_sub_one_div_natCast)
    (tendstoLocallyUniformlyOn_const_fun _)
  have ht3 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega
    (continuousOn_const.mul hf3_cont) hf4_cont ht3a hB_sub
  have hall := tendstoLocallyUniformlyOn_add isOpen_slitOmega
    (tendstoLocallyUniformlyOn_add isOpen_slitOmega ht1 ht2) ht3
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega] at hall ⊢
  intro K hKU hK
  refine tendstoUniformlyOn_congr_eq (hall K hKU hK) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn z hz
    have hzΩ := hKU hz
    rw [logDeriv_xiTilde_eq hn hzΩ]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2n1 : ((2 * n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0, h2n1]
    ring
  · intro z hz
    rw [← limitLogDeriv_from_eulerian_logDeriv (hKU hz)]
    simp only [Pi.mul_apply, zero_mul, add_zero]
    ring

/-- Normalized logarithmic derivative asymptotic for $\widetilde{\Lambda}_n$ on $\Omega$
(`arXiv:2602.16761` Lemma 16.1, cited at `article4.tex`, line 2202):
$\frac{1}{n} \frac{\widetilde{\Lambda}_n'(z)}{\widetilde{\Lambda}_n(z)} \to s_\infty(z)$ locally
uniformly on $\Omega$. -/
theorem tendstoLocallyUniformlyOn_logDeriv_lambdaTilde :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / (n : ℂ)) *
        logDeriv (fun w : ℂ ↦ ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval w) z)
      limitLogDeriv atTop slitOmega := by
  have hA_u :=
    tendstoLocallyUniformlyOn_comp_uParam tendstoLocallyUniformlyOn_eulerianAPoly_logDeriv
  have hA_sub : TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / ((2 * n : ℕ) : ℂ)) *
        logDeriv (fun w : ℂ ↦ (eulerianAPoly ℂ (2 * n)).eval w) (uParam z))
      (fun z ↦ -(1 / (1 - uParam z)) - 1 / (uParam z * Complex.log (uParam z)))
      atTop slitOmega :=
    tendstoLocallyUniformlyOn_comp_atTop hA_u tendsto_two_mul_nat_atTop
  obtain ⟨hf1_cont, hf2_cont, hf3_cont, hf4_cont⟩ := continuousOn_sqrt_terms_slitOmega
  have ht1 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega continuousOn_const hf1_cont
    (tendstoLocallyUniformlyOn_const_seq tendsto_two_sub_one_div_natCast)
    (tendstoLocallyUniformlyOn_const_fun _)
  have ht2 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega continuousOn_const hf2_cont
    (tendstoLocallyUniformlyOn_const_seq tendsto_neg_one_div_natCast)
    (tendstoLocallyUniformlyOn_const_fun _)
  have ht3a := tendstoLocallyUniformlyOn_mul isOpen_slitOmega continuousOn_const hf3_cont
    (tendstoLocallyUniformlyOn_const_seq (p := atTop) (c := fun _ : ℕ ↦ (2 : ℂ))
      tendsto_const_nhds)
    (tendstoLocallyUniformlyOn_const_fun _)
  have ht3 := tendstoLocallyUniformlyOn_mul isOpen_slitOmega
    (continuousOn_const.mul hf3_cont) hf4_cont ht3a hA_sub
  have hall := tendstoLocallyUniformlyOn_add isOpen_slitOmega
    (tendstoLocallyUniformlyOn_add isOpen_slitOmega ht1 ht2) ht3
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega] at hall ⊢
  intro K hKU hK
  refine tendstoUniformlyOn_congr_eq (hall K hKU hK) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn z hz
    have hzΩ := hKU hz
    rw [logDeriv_lambdaTilde_eq hn hzΩ]
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2n : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hn0, h2n]
    ring
  · intro z hz
    rw [← limitLogDeriv_from_eulerian_logDeriv (hKU hz)]
    simp only [Pi.mul_apply, zero_mul, add_zero]
    ring

/-- **Theorem `\label{thm:log-derivative-general-sequences}` (part 1)**:
If $c \neq 0$ and $A_k \neq 0$ for all $k \ge 1$, then
$$
s_n^\Xi(z) := \frac{1}{n} \frac{(P_n^\Xi)'(z)}{P_n^\Xi(z)} \longrightarrow
  \frac{1}{\sqrt{z}(1 + \sqrt{z})} +
    \frac{1}{\sqrt{z}(1 - \sqrt{z})}\left(u(z) + \frac{1 - u(z)}{\log u(z)}\right)
$$
locally uniformly on $\Omega$ (`article4.tex`, line 2095). -/
theorem tendstoLocallyUniformlyOn_logDeriv_iterXi (A : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hA : ∀ k, 1 ≤ k → A k ≠ 0) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / (n : ℂ)) *
        logDeriv (fun w : ℂ ↦ ((iterXi A c d n).map (algebraMap ℝ ℂ)).eval w) z)
      limitLogDeriv atTop slitOmega := by
  have hsum := tendstoLocallyUniformlyOn_add isOpen_slitOmega
    tendstoLocallyUniformlyOn_logDeriv_xiTilde (tendstoLocallyUniformlyOn_correctionXi d hc)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega] at hsum ⊢
  intro K hKU hK
  have hR_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega).mp
    tendstoLocallyUniformlyOn_ratioXi K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨mK, hmK_pos, hmK_le⟩ := exists_pos_min_norm_limitRatio hKne hK hKU
  have hα_lim := tendsto_abs_alphaXi hc
  rw [Metric.tendstoUniformlyOn_iff] at hR_unif
  have hN1 := hR_unif (mK / 2) (half_pos hmK_pos)
  have hN2 := hα_lim.eventually (eventually_gt_atTop (2 * |betaXi c d| / mK))
  have hN2' := hα_lim.eventually (eventually_gt_atTop 0)
  refine tendstoUniformlyOn_congr_eq (hsum K hKU hK) ?_ (fun _ _ ↦ by ring)
  filter_upwards [eventually_ge_atTop 2, hN1, hN2, hN2'] with n hn hn1 hn2 hn2' z hz
  have hzΩ := hKU hz
  have hXi0 : ((xiTilde n).map (algebraMap ℝ ℂ)).eval z ≠ 0 :=
    eval_map_ne_zero_of_allRootsInIoo (allRootsInIoo_xiTilde (by omega)) hzΩ
  have hP0 : ((iterXi A c d n).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    rw [eval_iterXi_eq_mul_ratio A c d hn hXi0]
    refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) hXi0) ?_
    · refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
      exact div_ne_zero (hA k (Finset.mem_Ico.mp hk).1) (aNorm_ne_zero (Finset.mem_Ico.mp hk).1)
    · intro h0
      have h1 := norm_sub_norm_le ((alphaXi n c : ℂ) * ratioXi n z) (-(betaXi c d : ℂ))
      have hsub : (alphaXi n c : ℂ) * ratioXi n z - -(betaXi c d : ℂ) =
          (alphaXi n c : ℂ) * ratioXi n z + (betaXi c d : ℂ) := by ring
      rw [hsub, h0, norm_zero, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at h1
      have hRn_lb : mK / 2 ≤ ‖ratioXi n z‖ := by
        have h2 := norm_sub_norm_le (limitRatio z) (ratioXi n z)
        have h3 := hn1 z hz
        rw [dist_eq_norm] at h3
        linarith [hmK_le z hz]
      have hm : |alphaXi n c| * (mK / 2) ≤ |alphaXi n c| * ‖ratioXi n z‖ :=
        mul_le_mul_of_nonneg_left hRn_lb hn2'.le
      have hmul : 2 * |betaXi c d| < |alphaXi n c| * mK := (div_lt_iff₀ hmK_pos).mp hn2
      linarith
  have hld := logDeriv_iterXi_eq A c d hn hXi0 hP0
  simpa only [logDeriv_apply] using hld.symm

/-- **Theorem `\label{thm:log-derivative-general-sequences}` (part 2)**:
If $c \neq 0$ and $B_k \neq 0$ for all $k \ge 1$, then
$$
s_n^\Lambda(z) := \frac{1}{n} \frac{(P_n^\Lambda)'(z)}{P_n^\Lambda(z)} \longrightarrow
  \frac{1}{\sqrt{z}(1 + \sqrt{z})} +
    \frac{1}{\sqrt{z}(1 - \sqrt{z})}\left(u(z) + \frac{1 - u(z)}{\log u(z)}\right)
$$
locally uniformly on $\Omega$ (`article4.tex`, line 2105). -/
theorem tendstoLocallyUniformlyOn_logDeriv_iterLambda (B : ℕ → ℝ) {c : ℝ} (d : ℝ) (hc : c ≠ 0)
    (hB : ∀ k, 1 ≤ k → B k ≠ 0) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (z : ℂ) ↦ (1 / (n : ℂ)) *
        logDeriv (fun w : ℂ ↦ ((iterLambda B c d n).map (algebraMap ℝ ℂ)).eval w) z)
      limitLogDeriv atTop slitOmega := by
  have hsum := tendstoLocallyUniformlyOn_add isOpen_slitOmega
    tendstoLocallyUniformlyOn_logDeriv_lambdaTilde (tendstoLocallyUniformlyOn_correctionLambda d hc)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega] at hsum ⊢
  intro K hKU hK
  have hR_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_slitOmega).mp
    tendstoLocallyUniformlyOn_ratioLambda K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [TendstoUniformlyOn]
  obtain ⟨mK, hmK_pos, hmK_le⟩ := exists_pos_min_norm_limitRatio hKne hK hKU
  have hα_lim := tendsto_abs_alphaLambda hc
  rw [Metric.tendstoUniformlyOn_iff] at hR_unif
  have hN1 := hR_unif (mK / 2) (half_pos hmK_pos)
  have hN2 := hα_lim.eventually (eventually_gt_atTop (2 * |betaLambda c d| / mK))
  have hN2' := hα_lim.eventually (eventually_gt_atTop 0)
  refine tendstoUniformlyOn_congr_eq (hsum K hKU hK) ?_ (fun _ _ ↦ by ring)
  filter_upwards [eventually_ge_atTop 2, hN1, hN2, hN2'] with n hn hn1 hn2 hn2' z hz
  have hzΩ := hKU hz
  have hLam0 : ((lambdaTilde n).map (algebraMap ℝ ℂ)).eval z ≠ 0 :=
    eval_map_ne_zero_of_allRootsInIoo (allRootsInIoo_lambdaTilde (by omega)) hzΩ
  have hP0 : ((iterLambda B c d n).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    rw [eval_iterLambda_eq_mul_ratio B c d hn hLam0]
    refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) hLam0) ?_
    · refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
      exact div_ne_zero (hB k (Finset.mem_Ico.mp hk).1) (bNorm_ne_zero k)
    · intro h0
      have h1 := norm_sub_norm_le ((alphaLambda n c : ℂ) * ratioLambda n z) (-(betaLambda c d : ℂ))
      have hsub : (alphaLambda n c : ℂ) * ratioLambda n z - -(betaLambda c d : ℂ) =
          (alphaLambda n c : ℂ) * ratioLambda n z + (betaLambda c d : ℂ) := by ring
      rw [hsub, h0, norm_zero, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at h1
      have hRn_lb : mK / 2 ≤ ‖ratioLambda n z‖ := by
        have h2 := norm_sub_norm_le (limitRatio z) (ratioLambda n z)
        have h3 := hn1 z hz
        rw [dist_eq_norm] at h3
        linarith [hmK_le z hz]
      have hm : |alphaLambda n c| * (mK / 2) ≤ |alphaLambda n c| * ‖ratioLambda n z‖ :=
        mul_le_mul_of_nonneg_left hRn_lb hn2'.le
      have hmul : 2 * |betaLambda c d| < |alphaLambda n c| * mK := (div_lt_iff₀ hmK_pos).mp hn2
      linarith
  have hld := logDeriv_iterLambda_eq B c d hn hLam0 hP0
  simpa only [logDeriv_apply] using hld.symm

end LogDerivativeAsymptotics

end Papers.arxiv_2604_13117
