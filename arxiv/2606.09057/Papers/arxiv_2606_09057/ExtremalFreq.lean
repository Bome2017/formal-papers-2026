module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, "Weighted Hardy Inequality in
   $l_2$", arXiv:2606.09057, https://arxiv.org/abs/2606.09057. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09057.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence, Uniqueness, and Kernel Bounds for the Extremal Frequency

This module proves that for every $n \ge 1$ and $0 \le \epsilon < 1$, the transcendental equation
$\tan(\alpha \ln(n + 1)) + \frac{2\alpha}{1 - \epsilon} = 0$ admits a unique solution
$\alpha \in \left(\frac{\pi}{2\ln(n+1)}, \frac{\pi}{\ln(n+1)}\right)$, and establishes positivity
and pointwise upper bounds for the associated extremal kernel $h_\epsilon(x)$ on $[1, n + 1]$.

## Main declarations

* `Papers.arxiv_2606_09057.existsUnique_isExtremalFreq`,
  `Papers.arxiv_2606_09057.extremalFreq_spec`, `Papers.arxiv_2606_09057.extremalFreq_unique`:
  existence and uniqueness of the extremal frequency `extremalFreq n ε`.
* `Papers.arxiv_2606_09057.extremalKernel_pos_of_mem_Ico`,
  `Papers.arxiv_2606_09057.extremalKernel_nonneg_of_mem_Icc`,
  `Papers.arxiv_2606_09057.extremalKernel_n_add_one`:
  strict positivity of $h_\epsilon(x)$ on $[1, n + 1)$ and vanishing at $x = n + 1$.
* `Papers.arxiv_2606_09057.extremalKernel_lt_bound`:
  pointwise upper estimate on $h_\epsilon(x)$ for $1 < x < n + 1$.

## Source correspondence

* `Weighted-Hardy-l2-01.11.24.tex` (`arXiv:2606.09057`):
  - Theorem `\ref{th2}` (`\eqref{S20}`, `\eqref{S6}`): `existsUnique_isExtremalFreq`,
    `extremalFreq_spec`, `extremalFreq_unique`.
  - Corollary `\ref{cor4}` proof (lines 279–283): `extremalKernel_lt_bound`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2606_09057

private lemma log_n_add_one_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Real.log ((n : ℝ) + 1) := by
  apply Real.log_pos
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma tan_eq_tan_sub_pi (θ : ℝ) : Real.tan θ = Real.tan (θ - Real.pi) := by
  have h := Real.tan_add_pi (θ - Real.pi)
  rwa [sub_add_cancel] at h

private lemma continuousOn_tan_Ioc :
    ContinuousOn Real.tan (Set.Ioc (Real.pi / 2) Real.pi) := by
  have hmaps : Set.MapsTo (fun θ ↦ θ - Real.pi) (Set.Ioc (Real.pi / 2) Real.pi)
      {x | Real.cos x ≠ 0} := by
    intro θ hθ
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩).ne'
  have hcomp : ContinuousOn (fun θ ↦ Real.tan (θ - Real.pi)) (Set.Ioc (Real.pi / 2) Real.pi) :=
    Real.continuousOn_tan.comp (continuous_id.sub continuous_const).continuousOn hmaps
  exact hcomp.congr fun θ _ ↦ tan_eq_tan_sub_pi θ

private lemma strictMonoOn_tan_Ioc :
    StrictMonoOn Real.tan (Set.Ioc (Real.pi / 2) Real.pi) := by
  intro x hx y hy hxy
  rw [tan_eq_tan_sub_pi x, tan_eq_tan_sub_pi y]
  refine Real.strictMonoOn_tan ?_ ?_ (by linarith)
  · exact ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩
  · exact ⟨by linarith [hy.1], by linarith [hy.2, Real.pi_pos]⟩

private noncomputable def secantEqFun (c θ : ℝ) : ℝ :=
  Real.tan θ + c * θ

private lemma continuousOn_secantEqFun (c : ℝ) :
    ContinuousOn (secantEqFun c) (Set.Ioc (Real.pi / 2) Real.pi) :=
  continuousOn_tan_Ioc.add (continuousOn_const.mul continuousOn_id)

private lemma strictMonoOn_secantEqFun {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (secantEqFun c) (Set.Ioc (Real.pi / 2) Real.pi) := by
  intro x hx y hy hxy
  unfold secantEqFun
  exact add_lt_add (strictMonoOn_tan_Ioc hx hy hxy) (mul_lt_mul_of_pos_left hxy hc)

/-- Existence and uniqueness of $\alpha \in (\pi / (2\ln(n+1)), \pi / \ln(n+1))$ solving
$\tan(\alpha \ln(n+1)) + \frac{2\alpha}{1-\epsilon} = 0$ for $n \ge 1$ and $0 \le \epsilon < 1$. -/
theorem existsUnique_isExtremalFreq {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∃! α : ℝ, IsExtremalFreq n ε α := by
  set L : ℝ := Real.log ((n : ℝ) + 1)
  have hL : 0 < L := log_n_add_one_pos hn
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  set c : ℝ := 2 / ((1 - ε) * L)
  have hc : 0 < c := by positivity
  set M : ℝ := c * Real.pi + 1
  have hM_pos : 0 < M := by positivity
  set η : ℝ := Real.arctan M
  have hη_pos : 0 < η := Real.arctan_pos.mpr hM_pos
  have hη_lt : η < Real.pi / 2 := Real.arctan_lt_pi_div_two M
  set θ₁ : ℝ := Real.pi - η
  have hθ₁_gt : Real.pi / 2 < θ₁ := by linarith
  have hθ₁_lt : θ₁ < Real.pi := by linarith
  have hθ₁_mem : θ₁ ∈ Set.Ioc (Real.pi / 2) Real.pi := ⟨hθ₁_gt, hθ₁_lt.le⟩
  have hπ_mem : Real.pi ∈ Set.Ioc (Real.pi / 2) Real.pi := ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hval_θ₁ : secantEqFun c θ₁ < 0 := by
    unfold secantEqFun
    have htan : Real.tan θ₁ = -M := by
      rw [show θ₁ = Real.pi - η from rfl, Real.tan_pi_sub, Real.tan_arctan]
    have hcθ₁ : c * θ₁ < c * Real.pi := mul_lt_mul_of_pos_left hθ₁_lt hc
    linarith
  have hval_π : 0 < secantEqFun c Real.pi := by
    unfold secantEqFun
    rw [Real.tan_pi, zero_add]
    exact mul_pos hc Real.pi_pos
  have hcont_Icc : ContinuousOn (secantEqFun c) (Set.Icc θ₁ Real.pi) :=
    (continuousOn_secantEqFun c).mono fun x hx ↦ ⟨lt_of_lt_of_le hθ₁_gt hx.1, hx.2⟩
  obtain ⟨θ₀, hθ₀_Icc, hθ₀_zero⟩ :=
    intermediate_value_Icc hθ₁_lt.le hcont_Icc ⟨hval_θ₁.le, hval_π.le⟩
  have hθ₀_ne_θ₁ : θ₀ ≠ θ₁ := fun h ↦ by linarith [h ▸ hθ₀_zero]
  have hθ₀_ne_π : θ₀ ≠ Real.pi := fun h ↦ by linarith [h ▸ hθ₀_zero]
  have hθ₀_Ioo : θ₀ ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨lt_of_lt_of_le hθ₁_gt hθ₀_Icc.1, lt_of_le_of_ne hθ₀_Icc.2 hθ₀_ne_π⟩
  have h_iff : ∀ α : ℝ, IsExtremalFreq n ε α ↔
      α * L ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ secantEqFun c (α * L) = 0 := by
    intro α
    rw [isExtremalFreq_iff]
    refine and_congr ?_ ?_
    · constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [div_lt_iff₀ (by positivity)] at h1
          linarith
        · rw [lt_div_iff₀ hL] at h2
          exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [div_lt_iff₀ (by positivity)]
          linarith
        · rw [lt_div_iff₀ hL]
          exact h2
    · unfold secantEqFun
      have hcα : c * (α * L) = 2 * α / (1 - ε) := by
        dsimp [c]
        field_simp [h1ε.ne', hL.ne']
      rw [hcα]
  refine ⟨θ₀ / L, ?_, ?_⟩
  · dsimp only
    rw [h_iff, div_mul_cancel₀ _ hL.ne']
    exact ⟨hθ₀_Ioo, hθ₀_zero⟩
  · intro α hα
    rw [h_iff] at hα
    have hθ_eq : α * L = θ₀ :=
      (strictMonoOn_secantEqFun hc).injOn
        ⟨hα.1.1, hα.1.2.le⟩ ⟨hθ₀_Ioo.1, hθ₀_Ioo.2.le⟩ (hα.2.trans hθ₀_zero.symm)
    exact (eq_div_iff hL.ne').mpr hθ_eq

/-- `extremalFreq n ε` satisfies `IsExtremalFreq n ε (extremalFreq n ε)`. -/
theorem extremalFreq_spec {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsExtremalFreq n ε (extremalFreq n ε) := by
  rw [extremalFreq_def]
  exact Classical.epsilon_spec (existsUnique_isExtremalFreq hn hε0 hε1).exists

/-- Uniqueness characterization of `extremalFreq n ε`. -/
theorem extremalFreq_unique {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {α : ℝ} (hα : IsExtremalFreq n ε α) : α = extremalFreq n ε :=
  (existsUnique_isExtremalFreq hn hε0 hε1).unique hα (extremalFreq_spec hn hε0 hε1)

/-- The extremal frequency lies in `(π / (2 ln(n+1)), π / ln(n+1))`. -/
theorem extremalFreq_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    extremalFreq n ε ∈
      Set.Ioo (Real.pi / (2 * Real.log ((n : ℝ) + 1))) (Real.pi / Real.log ((n : ℝ) + 1)) :=
  ((isExtremalFreq_iff n ε _).mp (extremalFreq_spec hn hε0 hε1)).1

/-- Positivity of `extremalFreq n ε`. -/
theorem extremalFreq_pos {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < extremalFreq n ε := by
  have hmem := extremalFreq_mem_Ioo hn hε0 hε1
  have hL := log_n_add_one_pos hn
  exact lt_trans (by positivity) hmem.1

/-- Defining equation $\tan(\alpha \ln(n+1)) + \frac{2\alpha}{1-\epsilon} = 0$ for
$\alpha = \text{extremalFreq } n\ \epsilon$. -/
theorem tan_extremalFreq_mul_log_add_eq_zero {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) :
    Real.tan (extremalFreq n ε * Real.log ((n : ℝ) + 1)) +
      2 * extremalFreq n ε / (1 - ε) = 0 :=
  ((isExtremalFreq_iff n ε _).mp (extremalFreq_spec hn hε0 hε1)).2

/-- The extremal kernel vanishes at the right endpoint $x = n + 1$. -/
theorem extremalKernel_n_add_one {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    extremalKernel ε (extremalFreq n ε) ((n : ℝ) + 1) = 0 := by
  rw [extremalKernel_def]
  set α := extremalFreq n ε
  set θ := α * Real.log ((n : ℝ) + 1)
  have hmem := extremalFreq_mem_Ioo hn hε0 hε1
  have hL := log_n_add_one_pos hn
  have hθ_gt : Real.pi / 2 < θ := by
    have := (div_lt_iff₀ (by positivity)).mp hmem.1
    dsimp [θ]
    linarith
  have hθ_lt : θ < Real.pi := (lt_div_iff₀ hL).mp hmem.2
  have hcos_ne : Real.cos θ ≠ 0 :=
    (Real.cos_neg_of_pi_div_two_lt_of_lt hθ_gt (by linarith)).ne
  have heq := tan_extremalFreq_mul_log_add_eq_zero hn hε0 hε1
  rw [Real.tan_eq_sin_div_cos] at heq
  have hlin : 2 * α / (1 - ε) * Real.cos θ + Real.sin θ = 0 := by
    have hmul := congrArg (fun z ↦ z * Real.cos θ) heq
    rw [zero_mul, add_mul, div_mul_cancel₀ _ hcos_ne] at hmul
    linarith
  rw [hlin, mul_zero]

/-- For $x \in [1, n + 1)$, the extremal kernel $h_\epsilon(x)$ is strictly positive. -/
theorem extremalKernel_pos_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {x : ℝ} (hx : x ∈ Set.Ico 1 ((n : ℝ) + 1)) :
    0 < extremalKernel ε (extremalFreq n ε) x := by
  rw [extremalKernel_def]
  set α := extremalFreq n ε
  have hα_pos : 0 < α := extremalFreq_pos hn hε0 hε1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
  have hrpow_pos : 0 < x ^ (-(1 + ε) / 2) := Real.rpow_pos_of_pos hx_pos _
  refine mul_pos hrpow_pos ?_
  set θ := α * Real.log x
  set θ₀ := α * Real.log ((n : ℝ) + 1)
  have hmem := extremalFreq_mem_Ioo hn hε0 hε1
  have hL := log_n_add_one_pos hn
  have hθ₀_gt : Real.pi / 2 < θ₀ := by
    have := (div_lt_iff₀ (by positivity)).mp hmem.1
    dsimp [θ₀]
    linarith
  have hθ₀_lt : θ₀ < Real.pi := (lt_div_iff₀ hL).mp hmem.2
  have hθ_nonneg : 0 ≤ θ := mul_nonneg hα_pos.le (Real.log_nonneg hx.1)
  have hθ_lt_θ₀ : θ < θ₀ := mul_lt_mul_of_pos_left (Real.log_lt_log hx_pos hx.2) hα_pos
  rcases le_or_gt θ (Real.pi / 2) with hθ_le_half | hθ_gt_half
  · have hcos_nonneg : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ_le_half⟩
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨hθ_nonneg, by linarith [Real.pi_pos]⟩
    rcases eq_or_lt_of_le hcos_nonneg with hcos0 | hcos_pos
    · have hθ_eq : θ = Real.pi / 2 := by
        by_contra hne
        have hlt : θ < Real.pi / 2 := lt_of_le_of_ne hθ_le_half hne
        have := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
        linarith
      rw [hθ_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · have hterm1 : 0 < 2 * α / (1 - ε) * Real.cos θ := by positivity
      linarith
  · have hcos_neg : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hθ_gt_half (by linarith)
    have htan_lt : Real.tan θ < Real.tan θ₀ :=
      strictMonoOn_tan_Ioc ⟨hθ_gt_half, by linarith⟩ ⟨hθ₀_gt, hθ₀_lt.le⟩ hθ_lt_θ₀
    have heq0 := tan_extremalFreq_mul_log_add_eq_zero hn hε0 hε1
    have htan_sum_neg : Real.tan θ + 2 * α / (1 - ε) < 0 := by
      dsimp [θ₀] at htan_lt
      linarith
    have hrew : 2 * α / (1 - ε) * Real.cos θ + Real.sin θ =
        Real.cos θ * (Real.tan θ + 2 * α / (1 - ε)) := by
      rw [Real.tan_eq_sin_div_cos, mul_add, mul_div_cancel₀ _ hcos_neg.ne]
      ring
    rw [hrew]
    exact mul_pos_of_neg_of_neg hcos_neg htan_sum_neg

/-- For $x \in [1, n + 1]$, the extremal kernel $h_\epsilon(x)$ is nonnegative. -/
theorem extremalKernel_nonneg_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {x : ℝ} (hx : x ∈ Set.Icc 1 ((n : ℝ) + 1)) :
    0 ≤ extremalKernel ε (extremalFreq n ε) x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [extremalKernel_n_add_one hn hε0 hε1]
  · exact (extremalKernel_pos_of_mem_Ico hn hε0 hε1 ⟨hx.1, hlt⟩).le

/-- Pointwise upper bound on $h_\epsilon(x)$ for $1 < x < n + 1$ (Corollary `\ref{cor4}` proof):
$$ 0 < h_\epsilon(x) < x^{-(1+\epsilon)/2}\alpha\left(\frac{2}{1-\epsilon} + |\ln x|\right)
   < \frac{\pi}{\ln(n+1)} x^{-(1+\epsilon)/2}\left(\frac{2}{1-\epsilon} + |\ln x|\right). $$ -/
theorem extremalKernel_lt_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {x : ℝ} (hx : x ∈ Set.Ioo 1 ((n : ℝ) + 1)) :
    0 < extremalKernel ε (extremalFreq n ε) x ∧
      extremalKernel ε (extremalFreq n ε) x <
        x ^ (-(1 + ε) / 2) * extremalFreq n ε * (2 / (1 - ε) + |Real.log x|) ∧
      x ^ (-(1 + ε) / 2) * extremalFreq n ε * (2 / (1 - ε) + |Real.log x|) <
        Real.pi / Real.log ((n : ℝ) + 1) * x ^ (-(1 + ε) / 2) *
          (2 / (1 - ε) + |Real.log x|) := by
  set α := extremalFreq n ε
  have hα_pos : 0 < α := extremalFreq_pos hn hε0 hε1
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hx_pos : 0 < x := lt_trans zero_lt_one hx.1
  have hrpow_pos : 0 < x ^ (-(1 + ε) / 2) := Real.rpow_pos_of_pos hx_pos _
  have hlog_pos : 0 < Real.log x := Real.log_pos hx.1
  refine ⟨extremalKernel_pos_of_mem_Ico hn hε0 hε1 ⟨hx.1.le, hx.2⟩, ?_, ?_⟩
  · rw [extremalKernel_def]
    have hcos_le : Real.cos (α * Real.log x) ≤ 1 := Real.cos_le_one _
    have hsin_lt : Real.sin (α * Real.log x) < α * Real.log x :=
      Real.sin_lt (mul_pos hα_pos hlog_pos)
    have hinner : 2 * α / (1 - ε) * Real.cos (α * Real.log x) + Real.sin (α * Real.log x) <
        α * (2 / (1 - ε) + |Real.log x|) := by
      rw [abs_of_pos hlog_pos]
      have hm : 2 * α / (1 - ε) * Real.cos (α * Real.log x) ≤ 2 * α / (1 - ε) * 1 :=
        mul_le_mul_of_nonneg_left hcos_le (by positivity)
      linarith [show α * (2 / (1 - ε) + Real.log x) =
        2 * α / (1 - ε) * 1 + α * Real.log x by ring]
    calc x ^ (-(1 + ε) / 2) *
          (2 * α / (1 - ε) * Real.cos (α * Real.log x) + Real.sin (α * Real.log x))
        < x ^ (-(1 + ε) / 2) * (α * (2 / (1 - ε) + |Real.log x|)) :=
          mul_lt_mul_of_pos_left hinner hrpow_pos
      _ = x ^ (-(1 + ε) / 2) * α * (2 / (1 - ε) + |Real.log x|) := by ring
  · have hα_lt : α < Real.pi / Real.log ((n : ℝ) + 1) :=
      (extremalFreq_mem_Ioo hn hε0 hε1).2
    have hfac_pos : 0 < x ^ (-(1 + ε) / 2) * (2 / (1 - ε) + |Real.log x|) := by positivity
    calc x ^ (-(1 + ε) / 2) * α * (2 / (1 - ε) + |Real.log x|)
        = α * (x ^ (-(1 + ε) / 2) * (2 / (1 - ε) + |Real.log x|)) := by ring
      _ < Real.pi / Real.log ((n : ℝ) + 1) *
            (x ^ (-(1 + ε) / 2) * (2 / (1 - ε) + |Real.log x|)) :=
          mul_lt_mul_of_pos_right hα_lt hfac_pos
      _ = Real.pi / Real.log ((n : ℝ) + 1) * x ^ (-(1 + ε) / 2) *
            (2 / (1 - ε) + |Real.log x|) := by ring

end Papers.arxiv_2606_09057
