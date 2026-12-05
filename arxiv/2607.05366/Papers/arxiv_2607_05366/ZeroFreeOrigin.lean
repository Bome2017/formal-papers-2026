module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.MartingaleConvergence

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Zeros of the Martingale Limit and Tree Depth Bounds

This module formalizes Section 3.2 ("Zeros of the limit") of Emmanuel Kammerer
(`arXiv:2607.05366v1`), establishing:

1. **Lemma 3.5 (`\label{lemme controle hauteur totale}`)**: for every $\varepsilon \in (0, 1)$,
   $\mathbb{E}[e^{(1 - \varepsilon) d(\mathcal{T}_n)} / n^{e / c}] \to 0$ (in particular, the
   sequence is bounded in $L^1$), and almost surely $d(\mathcal{T}_n) \le (3 + 2 e / c) \log n$
   for all sufficiently large $n$.
2. **Corollary 3.6 (`\label{cor controle transformee de Laplace}`)**: almost surely,
   $\log \mathcal{L}_n(0) / \log n \to 1$ as $n \to \infty$.
3. **Lemma 3.7 (`\label{lemme limite non nulle}`)**: almost surely $M_\infty(0) > 0$, and
   consequently the real zero set $\{x \in (-\infty, 1) : M_\infty(x) = 0\}$ is at most countable
   and consists of isolated points, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.tendsto_integral_exp_treeDepth_div`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.bdd_integral_exp_treeDepth_div`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_eventually_treeDepth_le`:
  Lemma 3.5 ($L^1$ exponential tree-depth control and almost-sure logarithmic upper bound).
* `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_tendsto_log_profileLaplace_zero`:
  Corollary 3.6 ($\log \mathcal{L}_n(0) \sim \log n$ almost surely).
* `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_pos_profileMartingaleLimit_zero`,
  `Papers.«arxiv-2607.05366».IsDepthWeightedTreeProcess.ae_countable_isolated_zeros_limit`:
  Lemma 3.7 ($M_\infty(0) > 0$ a.s. and countability/isolation of real zeros on $(-\infty, 1)$).

## Source correspondence

* Section 3.2, Lemma 3.5 (`depth_weighted_trees.tex`, `\label{lemme controle hauteur totale}`,
  lines 524–539): `tendsto_integral_exp_treeDepth_div`, `bdd_integral_exp_treeDepth_div`,
  `ae_eventually_treeDepth_le`.
* Section 3.2, Corollary 3.6 (`depth_weighted_trees.tex`,
  `\label{cor controle transformee de Laplace}`, lines 542–555):
  `ae_tendsto_log_profileLaplace_zero`.
* Section 3.2, Lemma 3.7 (`depth_weighted_trees.tex`, `\label{lemme limite non nulle}`,
  lines 560–629): `ae_pos_profileMartingaleLimit_zero`, `ae_countable_isolated_zeros_limit`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Elementary logarithmic and convexity helpers -/

private lemma log_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x ∧ x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  have h1x : 1 ≤ 1 + x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  refine ⟨Real.log_nonneg h1x, ?_, ?_⟩
  · linarith [Real.log_le_sub_one_of_pos h1x_pos]
  · have hrat : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg hx 3]
    exact hrat.trans (Real.le_log_one_add_of_nonneg hx)

private lemma convex_stripE (β : ℝ) : Convex ℝ (stripE β) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  obtain ⟨hre₁, him₁⟩ := mem_stripE.mp hz₁
  obtain ⟨hre₂, him₂⟩ := mem_stripE.mp hz₂
  rw [mem_stripE]
  have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.add_re]
  have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.add_im]
  rw [hre, him]
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rwa [hab, one_mul]
    · have h1 : a * z₁.re < a * (1 - 2 * β) := mul_lt_mul_of_pos_left hre₁ ha_pos
      have h2 : b * z₂.re ≤ b * (1 - 2 * β) := mul_le_mul_of_nonneg_left hre₂.le hb
      calc a * z₁.re + b * z₂.re
          < a * (1 - 2 * β) + b * (1 - 2 * β) := add_lt_add_of_lt_of_le h1 h2
        _ = (a + b) * (1 - 2 * β) := by ring
        _ = 1 - 2 * β := by rw [hab, one_mul]
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢; rwa [hab, one_mul]
    · calc |a * z₁.im + b * z₂.im|
          ≤ |a * z₁.im| + |b * z₂.im| := abs_add_le _ _
        _ = a * |z₁.im| + b * |z₂.im| := by
            rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_nonneg hb]
        _ < a * (β / 2) + b * (β / 2) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left him₁ ha_pos)
              (mul_le_mul_of_nonneg_left him₂.le hb)
        _ = β / 2 := by rw [← add_mul, hab, one_mul]

private lemma isolated_and_countable_real_zeros_of_differentiableOn {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F martingaleDomain) (hF0 : F 0 ≠ 0) :
    let Z : Set ℝ := {x : ℝ | x < 1 ∧ F (x : ℂ) = 0}
    0 ∉ Z ∧ Z.Countable ∧ ∀ x ∈ Z, ∃ r > 0, Set.Ioo (x - r) (x + r) ∩ Z = {x} := by
  intro Z
  have h0_not : (0 : ℝ) ∉ Z := fun h ↦ hF0 (by simpa using h.2)
  have hiso : ∀ x ∈ Z, ∃ r > 0, Set.Ioo (x - r) (x + r) ∩ Z = {x} := fun x hx ↦ by
    let β : ℝ := min (1 / 4) ((1 - x) / 4)
    have hβ_pos : 0 < β := lt_min (by norm_num) (by linarith [hx.1])
    have hβ_lt : β < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hβ_pos, hβ_lt⟩
    have h0_mem : (0 : ℂ) ∈ stripE β := by
      rw [mem_stripE]
      simp only [Complex.zero_re, Complex.zero_im, abs_zero]
      exact ⟨by linarith [min_le_left (1 / 4) ((1 - x) / 4)], half_pos hβ_pos⟩
    have hx_mem : (x : ℂ) ∈ stripE β := by
      rw [mem_stripE]
      simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [min_le_right (1 / 4) ((1 - x) / 4), hx.1], half_pos hβ_pos⟩
    have han : AnalyticOnNhd ℂ F (stripE β) :=
      (hdiff.mono (stripE_subset_martingaleDomain hβ)).analyticOnNhd (isOpen_stripE β)
    have hnot_freq : ¬∃ᶠ z in 𝓝[≠] (x : ℂ), F z = 0 := fun hfreq ↦
      hF0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_stripE β).isPreconnected hx_mem hfreq h0_mem)
    rw [Filter.not_frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot_freq
    obtain ⟨r, hr_pos, hr⟩ := hnot_freq
    refine ⟨r, hr_pos, Set.Subset.antisymm (fun y ⟨hy_Ioo, hyZ⟩ ↦ ?_) (fun y hy ↦ ?_)⟩
    · rw [Set.mem_singleton_iff]
      by_contra hne
      have hdist : dist (y : ℂ) (x : ℂ) < r := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩
      exact hr hdist (fun h ↦ hne (Complex.ofReal_injective h)) hyZ.2
    · rw [Set.mem_singleton_iff.mp hy]
      exact ⟨⟨by linarith, by linarith⟩, hx⟩
  refine ⟨h0_not, ?_, hiso⟩
  choose r hr_pos hr_iso using fun x : Z ↦ hiso x.1 x.2
  have hrat : ∀ x : Z, ∃ q : ℚ, x.1 - r x / 2 < (q : ℝ) ∧ (q : ℝ) < x.1 + r x / 2 :=
    fun x ↦ exists_rat_btwn (by linarith [hr_pos x])
  choose q hq using hrat
  have hq_inj : Function.Injective q := fun x y hxy ↦ by
    by_contra hne
    have hxy_val : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hne
    have hqx := hq x
    have hqy := hq y
    rw [hxy] at hqx
    have hdist_lt : |x.1 - y.1| < r x / 2 + r y / 2 :=
      abs_lt.mpr ⟨by linarith [hqx.1, hqy.2], by linarith [hqx.2, hqy.1]⟩
    rcases le_total (r x) (r y) with hle | hle
    · have hy_not : x.1 ∉ Set.Ioo (y.1 - r y) (y.1 + r y) := fun hmem ↦
        hxy_val (Set.mem_singleton_iff.mp (hr_iso y ▸ ⟨hmem, x.2⟩))
      have hge : r y ≤ |x.1 - y.1| := by
        by_contra hlt; push Not at hlt
        obtain ⟨h1, h2⟩ := abs_lt.mp hlt
        exact hy_not ⟨by linarith, by linarith⟩
      linarith
    · have hx_not : y.1 ∉ Set.Ioo (x.1 - r x) (x.1 + r x) := fun hmem ↦
        hxy_val.symm (Set.mem_singleton_iff.mp (hr_iso x ▸ ⟨hmem, y.2⟩))
      have hge : r x ≤ |x.1 - y.1| := by
        by_contra hlt; push Not at hlt
        obtain ⟨h1, h2⟩ := abs_lt.mp hlt
        exact hx_not ⟨by linarith, by linarith⟩
      linarith
  exact Set.countable_coe_iff.mp hq_inj.countable

/-! ### Section 3.2: Lemma 3.5, Corollary 3.6, and Lemma 3.7 -/

namespace IsDepthWeightedTreeProcess

section ZeroFreeOrigin

variable {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : (k : ℕ) → Ω → RecursiveTree k}

private lemma integrable_comp_tree_real (hT : IsDepthWeightedTreeProcess f P T) (n : ℕ)
    (g : RecursiveTree n → ℝ) : Integrable (fun ω ↦ g (T n ω)) P := by
  have hm := ((measurable_of_countable g).comp (hT.measurable_tree n)).stronglyMeasurable
  refine (MemLp.of_bound hm.aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun t : RecursiveTree n ↦ ‖g t‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.le_sup' (fun t : RecursiveTree n ↦ ‖g t‖) (Finset.mem_univ (T n ω)))).integrable le_rfl

/-- Lemma 3.5 (`\label{lemme controle hauteur totale}`), asymptotic $o(1)$ form: for every
$\varepsilon \in (0, 1)$,
$\lim_{n \to \infty} \mathbb{E}[e^{(1 - \varepsilon) d(\mathcal{T}_n)} / n^{e / c}] = 0$. -/
theorem tendsto_integral_exp_treeDepth_div (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ ω, Real.exp ((1 - ε) * ((T n ω).treeDepth : ℝ)) /
        (n : ℝ) ^ (Real.exp 1 / c) ∂P)
      Filter.atTop (nhds 0) := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  let z : ℝ := 1 - ε / 2
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε.1
  have hz_lt1 : z < 1 := by dsimp only [z]; linarith [hε.1]
  have hz_E' : (z : ℂ) ∈ halfPlaneEPrime := by rw [mem_halfPlaneEPrime, Complex.ofReal_re]; linarith
  obtain ⟨C_δ, hCδ_ge1, hCδ⟩ := h_erg.exp_neg_logWeightSum_bounds hδ_pos
  have hCδ_pos : 0 < C_δ := zero_lt_one.trans_le hCδ_ge1
  obtain ⟨_, _, hC_norm⟩ := normProd_ofReal_asymptotic_O1 hf 1
  obtain ⟨B_h, hBh_nn, hB_h⟩ := hf.invWeightSum_log_bounds
  let M₀ : ℝ := ∫ ω, (profileMartingale f c T (baseStep c) ω (z : ℂ)).re ∂P
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun ω ↦
    (profileMartingale_real_pos hf.pos c T (baseStep c) ω z).le
  let K_const : ℝ := C_δ * Real.exp (Real.exp z * B_h) * M₀
  have hexp_neg : Real.exp z / c - Real.exp 1 / c < 0 :=
    sub_neg.mpr (div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hz_lt1) hc)
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ K_const * (n : ℝ) ^ (Real.exp z / c - Real.exp 1 / c))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp
      tendsto_natCast_atTop_atTop).const_mul K_const
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦
      integral_nonneg fun ω ↦
        div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    ?_ htend
  filter_upwards [Filter.eventually_ge_atTop (baseStep c)] with n hn
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) ((hf.eight_le_baseStep).trans hn))
  have hpt : ∀ ω : Ω, Real.exp ((1 - ε) * ((T n ω).treeDepth : ℝ)) ≤
      C_δ * Real.exp (Real.exp z * B_h) * (n : ℝ) ^ (Real.exp z / c) *
        (profileMartingale f c T n ω (z : ℂ)).re := fun ω ↦ by
    set d := (T n ω).treeDepth
    have hd_lb : C_δ⁻¹ * Real.exp ((1 - ε) * (d : ℝ)) ≤
        Real.exp (z * (d : ℝ) - logWeightSum f d) := by
      have h1 := (hCδ d).1
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (z * (d : ℝ))).le
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add] at hmul
      refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
      · congr 1; congr 1; dsimp only [z, δ]; ring
      · congr 1; ring
    have hL_lb : Real.exp ((1 - ε) * (d : ℝ)) ≤ C_δ * ((T n ω).profileLaplace f (z : ℂ)).re := by
      have h := hd_lb.trans ((T n ω).exp_treeDepth_le_profileLaplace_ofReal_re f z)
      have hmul := mul_le_mul_of_nonneg_left h hCδ_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hCδ_pos.ne', one_mul] at hmul
    obtain ⟨r, _, hr_np, hC_eq⟩ := hC_norm T ω hn z hz_lt1.le
    have hC_le : (normProd f c T n ω (z : ℂ)).re ≤
        Real.exp (Real.exp z * B_h) * (n : ℝ) ^ (Real.exp z / c) := by
      rw [hC_eq, Real.rpow_def_of_pos hn_pos, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hh := (hB_h T hn ω).2
      have hmul := mul_le_mul_of_nonneg_left hh (Real.exp_pos z).le
      linarith [show Real.exp z * (1 / c * Real.log (n : ℝ) + B_h) =
        Real.exp z * B_h + Real.log (n : ℝ) * (Real.exp z / c) by ring]
    have hL_eq : ((T n ω).profileLaplace f (z : ℂ)).re =
        (normProd f c T n ω (z : ℂ)).re * (profileMartingale f c T n ω (z : ℂ)).re := by
      rw [profileMartingale_ofReal_re,
        mul_div_cancel₀ _ (normProd_real_pos hf.pos c T n ω z).ne']
    calc Real.exp ((1 - ε) * (d : ℝ))
        ≤ C_δ * ((normProd f c T n ω (z : ℂ)).re * (profileMartingale f c T n ω (z : ℂ)).re) := by
          rwa [hL_eq] at hL_lb
      _ ≤ C_δ * (Real.exp (Real.exp z * B_h) * (n : ℝ) ^ (Real.exp z / c) *
            (profileMartingale f c T n ω (z : ℂ)).re) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hC_le (profileMartingale_real_pos hf.pos c T n ω z).le)
            hCδ_pos.le
      _ = C_δ * Real.exp (Real.exp z * B_h) * (n : ℝ) ^ (Real.exp z / c) *
            (profileMartingale f c T n ω (z : ℂ)).re := by ring
  have hint_lhs : Integrable (fun ω ↦ Real.exp ((1 - ε) * ((T n ω).treeDepth : ℝ))) P :=
    hT.integrable_comp_tree_real n fun t ↦ Real.exp ((1 - ε) * (t.treeDepth : ℝ))
  have hint_M : Integrable (fun ω ↦ (profileMartingale f c T n ω (z : ℂ)).re) P :=
    Complex.reCLM.integrable_comp (hT.integrable_profileMartingale hf n hz_E')
  have hint_M0 : Integrable (fun ω ↦ (profileMartingale f c T (baseStep c) ω (z : ℂ)).re) P :=
    Complex.reCLM.integrable_comp (hT.integrable_profileMartingale hf (baseStep c) hz_E')
  have hE_M : ∫ ω, (profileMartingale f c T n ω (z : ℂ)).re ∂P = M₀ := by
    have heq := congrArg Complex.re (hT.integral_profileMartingale hf hz_E' hn)
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hT.integrable_profileMartingale hf n hz_E'),
      ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (hT.integrable_profileMartingale hf (baseStep c) hz_E')]
      at heq
    exact heq
  have hint_le : ∫ ω, Real.exp ((1 - ε) * ((T n ω).treeDepth : ℝ)) ∂P ≤
      K_const * (n : ℝ) ^ (Real.exp z / c) := by
    calc ∫ ω, Real.exp ((1 - ε) * ((T n ω).treeDepth : ℝ)) ∂P
        ≤ ∫ ω, C_δ * Real.exp (Real.exp z * B_h) * (n : ℝ) ^ (Real.exp z / c) *
            (profileMartingale f c T n ω (z : ℂ)).re ∂P :=
          integral_mono hint_lhs (hint_M.const_mul _) hpt
      _ = C_δ * Real.exp (Real.exp z * B_h) * (n : ℝ) ^ (Real.exp z / c) * M₀ := by
          rw [integral_const_mul, hE_M]
      _ = K_const * (n : ℝ) ^ (Real.exp z / c) := by dsimp only [K_const]; ring
  rw [integral_div]
  calc (∫ ω, Real.exp ((1 - ε) * ((T n ω).treeDepth : ℝ)) ∂P) / (n : ℝ) ^ (Real.exp 1 / c)
      ≤ (K_const * (n : ℝ) ^ (Real.exp z / c)) / (n : ℝ) ^ (Real.exp 1 / c) :=
        div_le_div_of_nonneg_right hint_le (Real.rpow_pos_of_pos hn_pos _).le
    _ = K_const * (n : ℝ) ^ (Real.exp z / c - Real.exp 1 / c) := by
        rw [mul_div_assoc, ← Real.rpow_sub hn_pos]

/-- Lemma 3.5 (`\label{lemme controle hauteur totale}`), $L^1$ boundedness form: for every
$\varepsilon \in (0, 1)$, $\sup_{n \ge 1} \mathbb{E}[e^{(1 - \varepsilon) d(\mathcal{T}_n)} /
n^{e / c}] < \infty$. -/
theorem bdd_integral_exp_treeDepth_div (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ B ≥ (0 : ℝ), ∀ n ≥ 1,
      ∫ ω, Real.exp ((1 - ε) * ((T n ω).treeDepth : ℝ)) /
        (n : ℝ) ^ (Real.exp 1 / c) ∂P ≤ B := by
  let g : ℕ → ℝ := fun n ↦
    ∫ ω, Real.exp ((1 - ε) * ((T n ω).treeDepth : ℝ)) / (n : ℝ) ^ (Real.exp 1 / c) ∂P
  have ht := hT.tendsto_integral_exp_treeDepth_div hf h_erg hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  let F_pref : ℝ := (Finset.range (max N 1)).sup' ⟨0, by simp⟩ fun k ↦ |g k|
  refine ⟨max 1 F_pref, le_trans zero_le_one (le_max_left _ _), fun n _ ↦ ?_⟩
  by_cases hnN : n < max N 1
  · exact (le_abs_self (g n)).trans
      ((Finset.le_sup' (fun k : ℕ ↦ |g k|) (Finset.mem_range.mpr hnN)).trans (le_max_right _ _))
  · push Not at hnN
    have hd := hN n ((le_max_left N 1).trans hnN)
    rw [Real.dist_eq, sub_zero] at hd
    exact ((le_abs_self (g n)).trans hd.le).trans (le_max_left _ _)

/-- Lemma 3.5 (`\label{lemme controle hauteur totale}`), almost-sure tree depth bound:
almost surely, for all sufficiently large $n$, $d(\mathcal{T}_n) \le (3 + 2 e / c) \log n$. -/
theorem ae_eventually_treeDepth_le (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
      ((T n ω).treeDepth : ℝ) ≤ (3 + 2 * Real.exp 1 / c) * Real.log (n : ℝ) := by
  obtain ⟨B, hB_nn, hB⟩ := hT.bdd_integral_exp_treeDepth_div hf h_erg
    (show (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  let s : ℕ → Set Ω := fun n ↦
    if n = 0 then ∅
    else {ω | (3 + 2 * Real.exp 1 / c) * Real.log (n : ℝ) < ((T n ω).treeDepth : ℝ)}
  have hs_bound : ∀ n : ℕ, P (s n) ≤
      if n = 0 then 0 else ENNReal.ofReal (B * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) := fun n ↦ by
    by_cases hn0 : n = 0
    · simp [s, hn0]
    · simp only [s, hn0, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      let X : Ω → ℝ := fun ω ↦
        Real.exp ((1 - 1 / 2) * ((T n ω).treeDepth : ℝ)) / (n : ℝ) ^ (Real.exp 1 / c)
      have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦
        div_nonneg (Real.exp_pos _).le (Real.rpow_pos_of_pos hn_pos _).le
      have hX_int : Integrable X P :=
        (hT.integrable_comp_tree_real n fun t ↦
          Real.exp ((1 - 1 / 2) * (t.treeDepth : ℝ))).div_const _
      have hsub : {ω | (3 + 2 * Real.exp 1 / c) * Real.log (n : ℝ) < ((T n ω).treeDepth : ℝ)} ⊆
          {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω} := fun ω hω ↦ by
        rw [Set.mem_ofPred_eq] at hω ⊢
        dsimp only [X]
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _), ← Real.rpow_add hn_pos,
          Real.rpow_def_of_pos hn_pos]
        refine Real.exp_le_exp.mpr ?_
        have hrew : Real.log (n : ℝ) * (3 / 2 + Real.exp 1 / c) =
            (1 / 2) * ((3 + 2 * Real.exp 1 / c) * Real.log (n : ℝ)) := by ring
        linarith
      have hmarkov : (n : ℝ) ^ (3 / 2 : ℝ) * P.real {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω} ≤
          ∫ ω, X ω ∂P := by
        have hm : MeasurableSet {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω} :=
          measurableSet_le measurable_const
            (((measurable_of_countable fun t : RecursiveTree n ↦
              Real.exp ((1 - 1 / 2) * (t.treeDepth : ℝ))).comp (hT.measurable_tree n)).div_const _)
        calc (n : ℝ) ^ (3 / 2 : ℝ) * P.real {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω}
            = ∫ _ω in {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω}, (n : ℝ) ^ (3 / 2 : ℝ) ∂P := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω}, X ω ∂P :=
                setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) hX_int.integrableOn
                  hm fun ω hω ↦ hω
          _ ≤ ∫ ω, X ω ∂P :=
                setIntegral_le_integral hX_int (Filter.Eventually.of_forall hX_nn)
      have hrpow_pos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have hP_le : P.real {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω} ≤ B * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [mul_one_div, le_div_iff₀' hrpow_pos]
        exact hmarkov.trans (hB n hn1)
      calc P {ω | (3 + 2 * Real.exp 1 / c) * Real.log (n : ℝ) < ((T n ω).treeDepth : ℝ)}
          ≤ P {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω} := measure_mono hsub
        _ = ENNReal.ofReal (P.real {ω | (n : ℝ) ^ (3 / 2 : ℝ) ≤ X ω}) :=
            (ofReal_measureReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal (B * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) := ENNReal.ofReal_le_ofReal hP_le
  have hsum_real : Summable (fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else B * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) := by
    have hs1 : Summable (fun n : ℕ ↦ B * (1 / (n : ℝ) ^ (3 / 2 : ℝ))) :=
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left B
    refine hs1.congr fun n ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0; norm_num
    · simp [hn0]
  have htsum_lt : (∑' n : ℕ, P (s n)) ≠ ⊤ := by
    have htop : (∑' n : ℕ, ENNReal.ofReal
        (if n = 0 then (0 : ℝ) else B * (1 / (n : ℝ) ^ (3 / 2 : ℝ)))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top htop (tsum_le_tsum fun n ↦ ?_)
    refine (hs_bound n).trans ?_
    split_ifs <;> simp
  filter_upwards [ae_eventually_notMem htsum_lt] with ω hω
  filter_upwards [hω, Filter.eventually_ge_atTop 1] with n hn_not hn1
  have hn0 : n ≠ 0 := by omega
  simp only [s, hn0, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at hn_not
  exact hn_not

/-- Corollary 3.6 (`\label{cor controle transformee de Laplace}`): almost surely,
$\log \mathcal{L}_n(0) / \log n \to 1$ as $n \to \infty$. -/
theorem ae_tendsto_log_profileLaplace_zero (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((T n ω).profileLaplace f 0).re / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  let H : ℝ := 3 + 2 * Real.exp 1 / c
  have hH_pos : 0 < H := by dsimp only [H]; positivity
  filter_upwards [hT.ae_eventually_treeDepth_le hf h_erg] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (4 * H)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨C_δ, hCδ_ge1, hCδ⟩ := h_erg.exp_neg_logWeightSum_bounds hδ_pos
  have hCδ_pos : 0 < C_δ := zero_lt_one.trans_le hCδ_ge1
  have ht_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ (Real.log C_δ + Real.log 2) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop ht_log
  filter_upwards [hω, Filter.eventually_ge_atTop 2,
    (tendsto_order.mp ht1).2 (ε / 2) (half_pos hε)] with n hd_le hn2 hsmall
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hL_lb : ((n : ℝ) + 1) * C_δ⁻¹ * Real.exp (-δ * H * Real.log (n : ℝ)) ≤
      ((T n ω).profileLaplace f 0).re := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, RecursiveTree.profileLaplace_ofReal_re]
    calc ((n : ℝ) + 1) * C_δ⁻¹ * Real.exp (-δ * H * Real.log (n : ℝ))
        = ∑ _v : Fin (n + 1), C_δ⁻¹ * Real.exp (-δ * H * Real.log (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      _ ≤ ∑ v : Fin (n + 1), Real.exp (0 * ((T n ω).depth v : ℝ) -
            logWeightSum f ((T n ω).depth v)) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [zero_mul, zero_sub]
            have hdv_le : (((T n ω).depth v : ℕ) : ℝ) ≤ H * Real.log (n : ℝ) :=
              (Nat.cast_le.mpr ((T n ω).depth_le_treeDepth v)).trans hd_le
            exact (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hCδ_pos.le)).trans
              (hCδ ((T n ω).depth v)).1
  have hL_ub : ((T n ω).profileLaplace f 0).re ≤
      ((n : ℝ) + 1) * C_δ * Real.exp (δ * H * Real.log (n : ℝ)) := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, RecursiveTree.profileLaplace_ofReal_re]
    calc ∑ v : Fin (n + 1), Real.exp (0 * ((T n ω).depth v : ℝ) -
            logWeightSum f ((T n ω).depth v))
        ≤ ∑ _v : Fin (n + 1), C_δ * Real.exp (δ * H * Real.log (n : ℝ)) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            rw [zero_mul, zero_sub]
            have hdv_le : (((T n ω).depth v : ℕ) : ℝ) ≤ H * Real.log (n : ℝ) :=
              (Nat.cast_le.mpr ((T n ω).depth_le_treeDepth v)).trans hd_le
            exact ((hCδ ((T n ω).depth v)).2).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hCδ_pos.le)
      _ = ((n : ℝ) + 1) * C_δ * Real.exp (δ * H * Real.log (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
  have hδH : δ * H = ε / 4 := by dsimp only [δ]; field_simp [hH_pos.ne']
  have hlog_lb : (1 - ε / 4) * Real.log (n : ℝ) - Real.log C_δ ≤
      Real.log ((T n ω).profileLaplace f 0).re := by
    have h1 : (n : ℝ) * C_δ⁻¹ * Real.exp (-δ * H * Real.log (n : ℝ)) ≤
        ((T n ω).profileLaplace f 0).re :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hCδ_pos.le))
        (Real.exp_pos _).le).trans hL_lb
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hn_pos.ne' (inv_ne_zero hCδ_pos.ne'), Real.log_inv, Real.log_exp] at h2
    have hmul_δH : -δ * H * Real.log (n : ℝ) = -(ε / 4) * Real.log (n : ℝ) := by
      rw [neg_mul, hδH, neg_mul]
    linarith [hmul_δH]
  have hlog_ub : Real.log ((T n ω).profileLaplace f 0).re ≤
      (1 + ε / 4) * Real.log (n : ℝ) + Real.log C_δ + Real.log 2 := by
    have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have h1 : ((T n ω).profileLaplace f 0).re ≤
        2 * (n : ℝ) * C_δ * Real.exp (δ * H * Real.log (n : ℝ)) :=
      hL_ub.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hn1_le hCδ_pos.le) (Real.exp_pos _).le)
    have hL0_pos : 0 < ((T n ω).profileLaplace f 0).re := by
      simpa using (T n ω).profileLaplace_real_pos f 0
    have h2 := Real.log_le_log hL0_pos h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) hCδ_pos.ne',
      Real.log_mul two_ne_zero hn_pos.ne', Real.log_exp, hδH] at h2
    linarith
  rw [Real.dist_eq, abs_lt]
  have hdiv_lb := (div_le_div_iff_of_pos_right hlog_pos).mpr hlog_lb
  have hdiv_ub := (div_le_div_iff_of_pos_right hlog_pos).mpr hlog_ub
  have hC_nn : 0 ≤ Real.log C_δ := Real.log_nonneg hCδ_ge1
  have h2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsplit_lb : ((1 - ε / 4) * Real.log (n : ℝ) - Real.log C_δ) / Real.log (n : ℝ) =
      1 - ε / 4 - Real.log C_δ / Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
  have hsplit_ub :
      ((1 + ε / 4) * Real.log (n : ℝ) + Real.log C_δ + Real.log 2) / Real.log (n : ℝ) =
        1 + ε / 4 + (Real.log C_δ + Real.log 2) / Real.log (n : ℝ) := by
    field_simp [hlog_pos.ne']; ring
  have hC_div_le : Real.log C_δ / Real.log (n : ℝ) ≤
      (Real.log C_δ + Real.log 2) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  rw [hsplit_lb] at hdiv_lb
  rw [hsplit_ub] at hdiv_ub
  exact ⟨by linarith, by linarith⟩

private lemma log_martingale_sq_step_le (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) {H C_e : ℝ} (hH_pos : 0 < H) (hCe_pos : 0 < C_e)
    (hCe : ∀ d : ℕ,
      C_e⁻¹ * Real.exp (-(1 / (16 * H)) * (d : ℝ)) ≤ Real.exp (-logWeightSum f d) ∧
        Real.exp (-logWeightSum f d) ≤ C_e * Real.exp ((1 / (16 * H)) * (d : ℝ)))
    {k n : ℕ} (hk : baseStep c ≤ k) (hkn : k ≤ n) :
    let A_ev : ℕ → Set Ω := fun m ↦
      T m ⁻¹' {t : RecursiveTree m |
        (t.treeDepth : ℝ) ≤ H * Real.log (m : ℝ) ∧
          (m : ℝ) ^ (3 / 4 : ℝ) ≤ (t.profileLaplace f 0).re}
    let E_ev : ℕ → ℕ → Set Ω := fun k₀ m ↦ ⋂ i ∈ Finset.Icc k₀ m, A_ev i
    let μ_log : ℕ → Ω → ℝ := fun m ω ↦ Real.log (profileMartingale f c T m ω 0).re
    let K_rec : ℝ := 2 * (2 * (C_e * Real.exp (1 / (16 * H))) ^ 2 + 2 * (1 / c) ^ 2)
    (∫ ω in E_ev k (n + 1), (μ_log (n + 1) ω) ^ 2 ∂P) ≤
      (1 + K_rec * (n : ℝ) ^ (-(5 / 4 : ℝ))) * (∫ ω in E_ev k n, (μ_log n ω) ^ 2 ∂P) +
        K_rec * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  intro A_ev E_ev μ_log K_rec
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  let ε_erg : ℝ := 1 / (16 * H)
  have hε_erg_pos : 0 < ε_erg := by dsimp only [ε_erg]; positivity
  let R_const : ℝ := 2 * (C_e * Real.exp ε_erg) ^ 2 + 2 * (1 / c) ^ 2
  have hA_meas_filt : ∀ m : ℕ, MeasurableSet[treeFiltration T m] (A_ev m) :=
    fun m ↦ hT.measurable_tree_filtration m trivial
  have hE_meas_filt : ∀ k₀ m : ℕ, MeasurableSet[treeFiltration T m] (E_ev k₀ m) := fun k₀ m ↦
    MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc k₀ m)) fun i hi ↦
      (treeFiltration T).mono (Finset.mem_Icc.mp hi).2 _ (hA_meas_filt i)
  have hE_meas : ∀ k₀ m : ℕ, MeasurableSet (E_ev k₀ m) :=
    fun k₀ m ↦ (treeFiltration T).le m _ (hE_meas_filt k₀ m)
  have hE_succ_sub : E_ev k (n + 1) ⊆ E_ev k n := fun ω hω ↦ by
    simp only [E_ev, Set.mem_iInter, Finset.mem_Icc] at hω ⊢
    exact fun i hi ↦ hω i ⟨hi.1, Nat.le_succ_of_le hi.2⟩
  have hE_mem_A : ∀ {ω : Ω}, ω ∈ E_ev k n → ω ∈ A_ev n := fun {ω} hω ↦ by
    simp only [E_ev, Set.mem_iInter, Finset.mem_Icc] at hω
    exact hω n ⟨hkn, le_rfl⟩
  have hμ_meas_filt : ∀ m : ℕ, Measurable[treeFiltration T m] (μ_log m) := fun m ↦
    Real.measurable_log.comp (Complex.continuous_re.measurable.comp
      (hT.measurable_profileMartingale_filtration c m 0))
  have hμ_bdd : ∀ m : ℕ, ∃ B ≥ (0 : ℝ), ∀ ω : Ω, |μ_log m ω| ≤ B := fun m ↦ by
    let L_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun t : RecursiveTree m ↦ (t.profileLaplace f 0).re
    let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun t : RecursiveTree m ↦ (t.profileLaplace f 0).re
    have hL_min_pos : 0 < L_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun t _ ↦ t.profileLaplace_real_pos f 0
    let C_max : ℝ := (1 + Real.exp (-2)) ^ (m - baseStep c)
    have hC_max_pos : 0 < C_max := by dsimp only [C_max]; positivity
    let B : ℝ := max |Real.log (L_min / C_max)| |Real.log L_max|
    refine ⟨B, le_trans (abs_nonneg _) (le_max_left _ _), fun ω ↦ ?_⟩
    have hM_pos : 0 < (profileMartingale f c T m ω 0).re := by
      simpa using profileMartingale_real_pos hf.pos c T m ω 0
    have hC_ub : (normProd f c T m ω 0).re ≤ C_max := by
      have h0_E' : (0 : ℂ) ∈ halfPlaneEPrime := by simp [mem_halfPlaneEPrime]
      have hnb := (normProd_norm_bounds hf T m ω h0_E').2.2
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, norm_normProd_ofReal hf.pos] at hnb
      simpa [C_max] using hnb
    have hM_lb : L_min / C_max ≤ (profileMartingale f c T m ω 0).re := by
      have hinf : L_min ≤ ((T m ω).profileLaplace f ((0 : ℝ) : ℂ)).re := by
        simpa using (Finset.inf'_le (fun t : RecursiveTree m ↦ (t.profileLaplace f 0).re)
          (Finset.mem_univ (T m ω)))
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re]
      exact div_le_div₀ (by simpa using ((T m ω).profileLaplace_real_pos f 0).le) hinf
        (normProd_real_pos hf.pos c T m ω 0) (by simpa using hC_ub)
    have hM_ub : (profileMartingale f c T m ω 0).re ≤ L_max := by
      have hsup : ((T m ω).profileLaplace f ((0 : ℝ) : ℂ)).re ≤ L_max := by
        simpa using (Finset.le_sup' (fun t : RecursiveTree m ↦ (t.profileLaplace f 0).re)
          (Finset.mem_univ (T m ω)))
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re]
      exact (div_le_self ((T m ω).profileLaplace_real_pos f 0).le
        (one_le_normProd_ofReal_re hf.pos c T m ω 0)).trans hsup
    have hlog_lb : Real.log (L_min / C_max) ≤ μ_log m ω :=
      Real.log_le_log (div_pos hL_min_pos hC_max_pos) hM_lb
    have hlog_ub : μ_log m ω ≤ Real.log L_max := Real.log_le_log hM_pos hM_ub
    have habs_l : |Real.log (L_min / C_max)| ≤ B := le_max_left _ _
    have habs_r : |Real.log L_max| ≤ B := le_max_right _ _
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (L_min / C_max))],
      by linarith [le_abs_self (Real.log L_max)]⟩
  have hμ_sq_int : ∀ m : ℕ, Integrable (fun ω ↦ (μ_log m ω) ^ 2) P := fun m ↦ by
    obtain ⟨B, _, hB⟩ := hμ_bdd m
    refine (MemLp.of_bound
      (((hμ_meas_filt m).pow_const 2).mono ((treeFiltration T).le m)
        le_rfl).stronglyMeasurable.aestronglyMeasurable
      (B ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
  have hn : baseStep c ≤ n := hk.trans hkn
  have hn1_ge : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n from lt_of_lt_of_le (by omega) (hf.eight_le_baseStep.trans hn))
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1_ge
  let δStep : RecursiveTree (n + 1) → ℝ := fun t' ↦
    Real.log ((t'.profileLaplace f 0).re / (t'.init.profileLaplace f 0).re) -
      Real.log (1 + 1 / t'.init.totalWeight f)
  have hμ_succ : ∀ ω : Ω, μ_log (n + 1) ω = μ_log n ω + δStep (T (n + 1) ω) := fun ω ↦ by
    dsimp only [μ_log, δStep]
    rw [hT.init_succ n ω]
    have hL1_pos : 0 < ((T (n + 1) ω).profileLaplace f 0).re := by
      simpa using (T (n + 1) ω).profileLaplace_real_pos f 0
    have hL_pos : 0 < ((T n ω).profileLaplace f 0).re := by
      simpa using (T n ω).profileLaplace_real_pos f 0
    have hC_pos : 0 < (normProd f c T n ω 0).re := by
      simpa using normProd_real_pos hf.pos c T n ω 0
    have hZ_pos : 0 < (T n ω).totalWeight f := (T n ω).totalWeight_pos hf.pos
    have hfac_pos : 0 < 1 + 1 / (T n ω).totalWeight f := by positivity
    have hC_succ : (normProd f c T (n + 1) ω 0).re =
        (normProd f c T n ω 0).re * (1 + 1 / (T n ω).totalWeight f) := by
      have hs := congrArg Complex.re (normProd_succ f c T hn ω 0)
      rw [Complex.exp_zero, show (1 : ℂ) + 1 / ((T n ω).totalWeight f : ℂ) =
          ((1 + 1 / (T n ω).totalWeight f : ℝ) : ℂ) by push_cast; rfl] at hs
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hs
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re,
      profileMartingale_ofReal_re, Complex.ofReal_zero, hC_succ,
      Real.log_div hL1_pos.ne' (mul_pos hC_pos hfac_pos).ne',
      Real.log_mul hC_pos.ne' hfac_pos.ne', Real.log_div hL_pos.ne' hC_pos.ne',
      Real.log_div hL1_pos.ne' hL_pos.ne']
    ring
  have hsq_decomp : (fun ω ↦ (μ_log (n + 1) ω) ^ 2) =
      (fun ω ↦ (μ_log n ω) ^ 2) +
        ((fun ω ↦ (2 * μ_log n ω) * δStep (T (n + 1) ω)) +
          fun ω ↦ (δStep (T (n + 1) ω)) ^ 2) := by
    ext ω; simp only [Pi.add_apply]; rw [hμ_succ ω]; ring
  have hδ_int : Integrable (fun ω ↦ δStep (T (n + 1) ω)) P :=
    hT.integrable_comp_tree_real (n + 1) δStep
  have hδ_sq_int : Integrable (fun ω ↦ (δStep (T (n + 1) ω)) ^ 2) P :=
    hT.integrable_comp_tree_real (n + 1) fun t' ↦ (δStep t') ^ 2
  have hcross_int : Integrable (fun ω ↦ (2 * μ_log n ω) * δStep (T (n + 1) ω)) P := by
    obtain ⟨B, hB_nn, hB⟩ := hμ_bdd n
    let D_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun t' : RecursiveTree (n + 1) ↦ |δStep t'|
    refine (MemLp.of_bound
      ((((hμ_meas_filt n).const_mul 2).mono ((treeFiltration T).le n) le_rfl).mul
        ((measurable_of_countable δStep).comp
          (hT.measurable_tree (n + 1)))).stronglyMeasurable.aestronglyMeasurable
      (2 * B * D_max) (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hB ω) zero_le_two)
      (Finset.le_sup' (fun t' : RecursiveTree (n + 1) ↦ |δStep t'|)
        (Finset.mem_univ (T (n + 1) ω)))
      (abs_nonneg _) (by positivity)
  have hce_μ2 : P[fun ω ↦ (μ_log n ω) ^ 2 | treeFiltration T n] = fun ω ↦ (μ_log n ω) ^ 2 :=
    condExp_of_stronglyMeasurable ((treeFiltration T).le n)
      ((hμ_meas_filt n).pow_const 2).stronglyMeasurable (hμ_sq_int n)
  have hce_cross : P[fun ω ↦ (2 * μ_log n ω) * δStep (T (n + 1) ω) | treeFiltration T n] =ᵐ[P]
      fun ω ↦ (2 * μ_log n ω) * P[fun ω' ↦ δStep (T (n + 1) ω') | treeFiltration T n] ω := by
    simpa only [ContinuousLinearMap.mul_apply'] using
      condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℝ)
        ((hμ_meas_filt n).const_mul 2).stronglyMeasurable hcross_int hδ_int
  have hce_add1 := condExp_add (hμ_sq_int n) (hcross_int.add hδ_sq_int) (treeFiltration T n)
  have hce_add2 := condExp_add hcross_int hδ_sq_int (treeFiltration T n)
  let α_n : ℝ := K_rec * (n : ℝ) ^ (-(5 / 4 : ℝ))
  have hα_nn : 0 ≤ α_n := by dsimp only [α_n, K_rec]; positivity
  have hae_bound : ∀ᵐ ω ∂P, ω ∈ E_ev k n →
      P[fun ω' ↦ (μ_log (n + 1) ω') ^ 2 | treeFiltration T n] ω ≤
        (1 + α_n) * (μ_log n ω) ^ 2 + α_n := by
    filter_upwards [hce_add1, hce_add2, hce_cross, hT.condExp_step_real δStep,
      hT.condExp_step_real (fun t' ↦ (δStep t') ^ 2)] with ω ha1 ha2 h2 hs1 hs2 hωE
    obtain ⟨hd_le, hL_ge⟩ := hE_mem_A hωE
    set t := T n ω
    have hZ_pos : 0 < t.totalWeight f := t.totalWeight_pos hf.pos
    have hL_pos : 0 < (t.profileLaplace f 0).re := by simpa using t.profileLaplace_real_pos f 0
    let p_v : Fin (n + 1) → ℝ := fun v ↦ f (t.depth v) / t.totalWeight f
    let x_v : Fin (n + 1) → ℝ := fun v ↦
      Real.exp (-logWeightSum f (t.depth v + 1)) / (t.profileLaplace f 0).re
    let y_n : ℝ := 1 / t.totalWeight f
    have hp_nn : ∀ v, 0 ≤ p_v v := fun v ↦ div_nonneg (hf.pos _).le hZ_pos.le
    have hx_nn : ∀ v, 0 ≤ x_v v := fun v ↦ div_nonneg (Real.exp_pos _).le hL_pos.le
    have hy_nn : 0 ≤ y_n := by dsimp only [y_n]; positivity
    have hp_sum : ∑ v : Fin (n + 1), p_v v = 1 := by
      dsimp only [p_v]
      rw [← Finset.sum_div, ← t.totalWeight_def f, div_self hZ_pos.ne']
    have hpx_sum : ∑ v : Fin (n + 1), p_v v * x_v v = y_n := by
      have hterm : ∀ v : Fin (n + 1), p_v v * x_v v =
          (1 / t.totalWeight f) *
            (Real.exp (-logWeightSum f (t.depth v)) / (t.profileLaplace f 0).re) := fun v ↦ by
        dsimp only [p_v, x_v]
        have hfd := hf.pos (t.depth v)
        rw [exp_neg_logWeightSum_succ hfd]
        field_simp [hZ_pos.ne', hL_pos.ne', hfd.ne']
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div]
      have hsum_exp : ∑ v : Fin (n + 1), Real.exp (-logWeightSum f (t.depth v)) =
          (t.profileLaplace f 0).re := by
        rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, RecursiveTree.profileLaplace_ofReal_re]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [zero_mul, zero_sub]
      rw [hsum_exp, div_self hL_pos.ne', mul_one]
    have hδ_attach : ∀ v : Fin (n + 1),
        δStep (t.attach v) = Real.log (1 + x_v v) - Real.log (1 + y_n) := fun v ↦ by
      dsimp only [δStep, x_v, y_n]
      rw [RecursiveTree.init_attach]
      have hLa : ((t.attach v).profileLaplace f 0).re =
          (t.profileLaplace f 0).re + Real.exp (-logWeightSum f (t.depth v + 1)) := by
        have h := congrArg Complex.re ((t.profileLaplace_attach v f 0))
        simp only [Complex.add_re, zero_mul, zero_sub, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp, Complex.ofReal_re] at h
        exact h
      rw [hLa, add_div, div_self hL_pos.ne']
    let S₁ : ℝ := ∑ v : Fin (n + 1), p_v v * (Real.log (1 + x_v v) - Real.log (1 + y_n))
    let S₂ : ℝ := ∑ v : Fin (n + 1), p_v v * (Real.log (1 + x_v v) - Real.log (1 + y_n)) ^ 2
    let R_ω : ℝ := 2 * (∑ v : Fin (n + 1), p_v v * (x_v v) ^ 2) + 2 * y_n ^ 2
    have hS₂_le : S₂ ≤ R_ω := by
      dsimp only [S₂, R_ω]
      calc ∑ v : Fin (n + 1), p_v v * (Real.log (1 + x_v v) - Real.log (1 + y_n)) ^ 2
          ≤ ∑ v : Fin (n + 1), p_v v * (2 * (x_v v) ^ 2 + 2 * y_n ^ 2) := by
            refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hp_nn v)
            obtain ⟨hlx0, hlx, _⟩ := log_one_add_bounds (hx_nn v)
            obtain ⟨hly0, hly, _⟩ := log_one_add_bounds hy_nn
            have h1 : (Real.log (1 + x_v v)) ^ 2 ≤ (x_v v) ^ 2 := pow_le_pow_left₀ hlx0 hlx 2
            have h2 : (Real.log (1 + y_n)) ^ 2 ≤ y_n ^ 2 := pow_le_pow_left₀ hly0 hly 2
            nlinarith [sq_nonneg (Real.log (1 + x_v v) + Real.log (1 + y_n))]
        _ = 2 * (∑ v : Fin (n + 1), p_v v * (x_v v) ^ 2) + 2 * y_n ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (2 : ℝ),
              mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    have hS₁_abs : |S₁| ≤ R_ω := by
      have hS₁_split : S₁ =
          (∑ v : Fin (n + 1), p_v v * Real.log (1 + x_v v)) - Real.log (1 + y_n) := by
        dsimp only [S₁]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      have hS₁_ub : S₁ ≤ y_n ^ 2 / 2 := by
        rw [hS₁_split]
        have hsum_le : ∑ v : Fin (n + 1), p_v v * Real.log (1 + x_v v) ≤ y_n := by
          rw [← hpx_sum]
          exact Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (log_one_add_bounds (hx_nn v)).2.1 (hp_nn v)
        linarith [(log_one_add_bounds hy_nn).2.2]
      have hS₁_lb : -(1 / 2) * (∑ v : Fin (n + 1), p_v v * (x_v v) ^ 2) ≤ S₁ := by
        rw [hS₁_split]
        have hsum_ge : y_n - (1 / 2) * (∑ v : Fin (n + 1), p_v v * (x_v v) ^ 2) ≤
            ∑ v : Fin (n + 1), p_v v * Real.log (1 + x_v v) := by
          rw [← hpx_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hlb := (log_one_add_bounds (hx_nn v)).2.2
          have hm := mul_le_mul_of_nonneg_left hlb (hp_nn v)
          linarith
        linarith [(log_one_add_bounds hy_nn).2.1]
      have hsum_sq_nn : 0 ≤ ∑ v : Fin (n + 1), p_v v * (x_v v) ^ 2 :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (hp_nn v) (sq_nonneg _)
      rw [abs_le]
      dsimp only [R_ω]
      exact ⟨by nlinarith [sq_nonneg y_n], by nlinarith [sq_nonneg y_n]⟩
    have hR_le : R_ω ≤ R_const * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
      have hx_sq_le : ∀ v : Fin (n + 1),
          (x_v v) ^ 2 ≤ (C_e * Real.exp ε_erg) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ)) := fun v ↦ by
        have hd_v : ((t.depth v + 1 : ℕ) : ℝ) ≤ H * Real.log (n : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
          linarith [show ((t.depth v : ℕ) : ℝ) ≤ (t.treeDepth : ℝ) from
            Nat.cast_le.mpr (t.depth_le_treeDepth v)]
        have hexp_ub : Real.exp (-logWeightSum f (t.depth v + 1)) ≤
            C_e * Real.exp ε_erg * (n : ℝ) ^ (1 / 16 : ℝ) := by
          calc Real.exp (-logWeightSum f (t.depth v + 1))
              ≤ C_e * Real.exp (ε_erg * ((t.depth v + 1 : ℕ) : ℝ)) := (hCe _).2
            _ ≤ C_e * Real.exp (ε_erg * (H * Real.log (n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd_v hε_erg_pos.le))
                  hCe_pos.le
            _ = C_e * Real.exp ε_erg * (n : ℝ) ^ (1 / 16 : ℝ) := by
                have hεH : ε_erg * H = 1 / 16 := by dsimp only [ε_erg]; field_simp [hH_pos.ne']
                have hlin : ε_erg * (H * Real.log (n : ℝ) + 1) =
                    ε_erg + Real.log (n : ℝ) * (1 / 16) := by
                  calc ε_erg * (H * Real.log (n : ℝ) + 1)
                      = ε_erg + (ε_erg * H) * Real.log (n : ℝ) := by ring
                    _ = ε_erg + Real.log (n : ℝ) * (1 / 16) := by rw [hεH]; ring
                rw [Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.exp_add, hlin]
        have hxv_ub : x_v v ≤ C_e * Real.exp ε_erg * (n : ℝ) ^ (-(11 / 16 : ℝ)) := by
          dsimp only [x_v]
          calc Real.exp (-logWeightSum f (t.depth v + 1)) / (t.profileLaplace f 0).re
              ≤ (C_e * Real.exp ε_erg * (n : ℝ) ^ (1 / 16 : ℝ)) / (n : ℝ) ^ (3 / 4 : ℝ) :=
                div_le_div₀ (by positivity) hexp_ub (Real.rpow_pos_of_pos hn_pos _) hL_ge
            _ = C_e * Real.exp ε_erg * (n : ℝ) ^ (-(11 / 16 : ℝ)) := by
                rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; norm_num
        calc (x_v v) ^ 2
            ≤ (C_e * Real.exp ε_erg * (n : ℝ) ^ (-(11 / 16 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (hx_nn v) hxv_ub 2
          _ = (C_e * Real.exp ε_erg) ^ 2 * (n : ℝ) ^ (-(11 / 8 : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le]
              norm_num
          _ ≤ (C_e * Real.exp ε_erg) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn1_ge (by norm_num)) (by positivity)
      have hy_sq_le : y_n ^ 2 ≤ (1 / c) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        have hZ_lb : c * (n : ℝ) ≤ t.totalWeight f :=
          (by nlinarith : c * (n : ℝ) ≤ c * ((n : ℝ) + 1)).trans (hf.totalWeight_bounds t).1
        have hy_ub : y_n ≤ (1 / c) * (n : ℝ) ^ (-1 : ℝ) := by
          dsimp only [y_n]
          rw [Real.rpow_neg_one]
          exact (one_div_le_one_div_of_le (mul_pos hc hn_pos) hZ_lb).trans_eq (by ring)
        calc y_n ^ 2
            ≤ ((1 / c) * (n : ℝ) ^ (-1 : ℝ)) ^ 2 := pow_le_pow_left₀ hy_nn hy_ub 2
          _ = (1 / c) ^ 2 * (n : ℝ) ^ (-2 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le]
              norm_num
          _ ≤ (1 / c) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn1_ge (by norm_num)) (by positivity)
      have hsum_x : ∑ v : Fin (n + 1), p_v v * (x_v v) ^ 2 ≤
          (C_e * Real.exp ε_erg) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        calc ∑ v : Fin (n + 1), p_v v * (x_v v) ^ 2
            ≤ ∑ v : Fin (n + 1),
                p_v v * ((C_e * Real.exp ε_erg) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ))) :=
              Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hx_sq_le v) (hp_nn v)
          _ = (C_e * Real.exp ε_erg) ^ 2 * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
              rw [← Finset.sum_mul, hp_sum, one_mul]
      dsimp only [R_ω, R_const]
      linarith
    have hce_val : P[fun ω' ↦ (μ_log (n + 1) ω') ^ 2 | treeFiltration T n] ω =
        (μ_log n ω) ^ 2 + (2 * μ_log n ω) * S₁ + S₂ := by
      rw [hsq_decomp]
      simp only [Pi.add_apply] at ha1 ha2
      rw [ha1, ha2, congrFun hce_μ2 ω, h2, hs1, hs2]
      simp_rw [hδ_attach]
      dsimp only [S₁, S₂, p_v]
      ring
    rw [hce_val]
    have hcross_le : (2 * μ_log n ω) * S₁ ≤ (1 + (μ_log n ω) ^ 2) * R_ω := by
      have hquad : 2 * |μ_log n ω| ≤ 1 + (μ_log n ω) ^ 2 := by
        have hsq := sq_nonneg (|μ_log n ω| - 1)
        rw [sub_sq, sq_abs, mul_one, one_pow] at hsq
        linarith
      calc (2 * μ_log n ω) * S₁
          ≤ |(2 * μ_log n ω) * S₁| := le_abs_self _
        _ = (2 * |μ_log n ω|) * |S₁| := by rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        _ ≤ (1 + (μ_log n ω) ^ 2) * |S₁| := mul_le_mul_of_nonneg_right hquad (abs_nonneg _)
        _ ≤ (1 + (μ_log n ω) ^ 2) * R_ω := mul_le_mul_of_nonneg_left hS₁_abs (by positivity)
    have h2R_le : 2 * R_ω ≤ α_n := by
      dsimp only [α_n, K_rec]
      change 2 * R_ω ≤ 2 * R_const * (n : ℝ) ^ (-(5 / 4 : ℝ))
      linarith [hR_le]
    have hR_le_α : R_ω ≤ α_n := by
      have hR_nn : 0 ≤ R_ω := (abs_nonneg S₁).trans hS₁_abs
      linarith
    calc (μ_log n ω) ^ 2 + (2 * μ_log n ω) * S₁ + S₂
        ≤ (μ_log n ω) ^ 2 + (1 + (μ_log n ω) ^ 2) * R_ω + R_ω :=
          add_le_add (add_le_add le_rfl hcross_le) hS₂_le
      _ = (μ_log n ω) ^ 2 + (μ_log n ω) ^ 2 * R_ω + 2 * R_ω := by ring
      _ ≤ (μ_log n ω) ^ 2 + (μ_log n ω) ^ 2 * α_n + α_n :=
          add_le_add
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR_le_α (sq_nonneg _))) h2R_le
      _ = (1 + α_n) * (μ_log n ω) ^ 2 + α_n := by ring
  have h1 : (∫ ω in E_ev k (n + 1), (μ_log (n + 1) ω) ^ 2 ∂P) ≤
      ∫ ω in E_ev k n, (μ_log (n + 1) ω) ^ 2 ∂P :=
    setIntegral_mono_set (hμ_sq_int (n + 1)).integrableOn
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hE_succ_sub)
  have h2 : ∫ ω in E_ev k n, (μ_log (n + 1) ω) ^ 2 ∂P =
      ∫ ω in E_ev k n, P[fun ω' ↦ (μ_log (n + 1) ω') ^ 2 | treeFiltration T n] ω ∂P :=
    (setIntegral_condExp ((treeFiltration T).le n) (hμ_sq_int (n + 1)) (hE_meas_filt k n)).symm
  have h3 : ∫ ω in E_ev k n, P[fun ω' ↦ (μ_log (n + 1) ω') ^ 2 | treeFiltration T n] ω ∂P ≤
      ∫ ω in E_ev k n, ((1 + α_n) * (μ_log n ω) ^ 2 + α_n) ∂P :=
    setIntegral_mono_ae_restrict integrable_condExp.integrableOn
      (((hμ_sq_int n).const_mul (1 + α_n)).add (integrable_const α_n)).integrableOn
      ((ae_restrict_iff' (hE_meas k n)).mpr hae_bound)
  have h4 : ∫ ω in E_ev k n, ((1 + α_n) * (μ_log n ω) ^ 2 + α_n) ∂P =
      (1 + α_n) * (∫ ω in E_ev k n, (μ_log n ω) ^ 2 ∂P) + α_n * P.real (E_ev k n) := by
    rw [integral_add ((hμ_sq_int n).const_mul _).integrableOn
        (integrableOn_const (measure_ne_top P _)),
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (P.real _)]
  have hP_le1 : P.real (E_ev k n) ≤ 1 := by
    calc P.real (E_ev k n) ≤ P.real Set.univ :=
          measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
      _ = 1 := probReal_univ
  calc (∫ ω in E_ev k (n + 1), (μ_log (n + 1) ω) ^ 2 ∂P)
      ≤ (1 + α_n) * (∫ ω in E_ev k n, (μ_log n ω) ^ 2 ∂P) + α_n * P.real (E_ev k n) :=
        h1.trans (h2.trans_le (h3.trans_eq h4))
    _ ≤ (1 + α_n) * (∫ ω in E_ev k n, (μ_log n ω) ^ 2 ∂P) + α_n * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hP_le1 hα_nn)
    _ = (1 + α_n) * (∫ ω in E_ev k n, (μ_log n ω) ^ 2 ∂P) + α_n := by ring

/-- Lemma 3.7 (`\label{lemme limite non nulle}`), strict positivity at the origin:
almost surely, $M_\infty(0) > 0$. -/
theorem ae_pos_profileMartingaleLimit_zero (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, 0 < (profileMartingaleLimit f c T ω 0).re := by
  have hc : 0 < c := (isBoundedWeight_iff.mp hf).1
  let H : ℝ := 3 + 2 * Real.exp 1 / c
  have hH_pos : 0 < H := by dsimp only [H]; positivity
  let A_ev : ℕ → Set Ω := fun n ↦
    T n ⁻¹' {t : RecursiveTree n |
      (t.treeDepth : ℝ) ≤ H * Real.log (n : ℝ) ∧
        (n : ℝ) ^ (3 / 4 : ℝ) ≤ (t.profileLaplace f 0).re}
  have hA_meas_filt : ∀ n : ℕ, MeasurableSet[treeFiltration T n] (A_ev n) :=
    fun n ↦ hT.measurable_tree_filtration n trivial
  have hA_meas : ∀ n : ℕ, MeasurableSet (A_ev n) :=
    fun n ↦ (treeFiltration T).le n _ (hA_meas_filt n)
  let E_ev : ℕ → ℕ → Set Ω := fun k n ↦ ⋂ i ∈ Finset.Icc k n, A_ev i
  have hE_meas_filt : ∀ k n : ℕ, MeasurableSet[treeFiltration T n] (E_ev k n) := fun k n ↦
    MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc k n)) fun i hi ↦
      (treeFiltration T).mono (Finset.mem_Icc.mp hi).2 _ (hA_meas_filt i)
  have hE_meas : ∀ k n : ℕ, MeasurableSet (E_ev k n) :=
    fun k n ↦ (treeFiltration T).le n _ (hE_meas_filt k n)
  let μ_log : ℕ → Ω → ℝ := fun n ω ↦ Real.log (profileMartingale f c T n ω 0).re
  have hμ_meas_filt : ∀ n : ℕ, Measurable[treeFiltration T n] (μ_log n) := fun n ↦
    Real.measurable_log.comp (Complex.continuous_re.measurable.comp
      (hT.measurable_profileMartingale_filtration c n 0))
  have hμ_bdd : ∀ n : ℕ, ∃ B ≥ (0 : ℝ), ∀ ω : Ω, |μ_log n ω| ≤ B := fun n ↦ by
    let L_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun t : RecursiveTree n ↦ (t.profileLaplace f 0).re
    let L_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
      fun t : RecursiveTree n ↦ (t.profileLaplace f 0).re
    have hL_min_pos : 0 < L_min :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun t _ ↦ t.profileLaplace_real_pos f 0
    let C_max : ℝ := (1 + Real.exp (-2)) ^ (n - baseStep c)
    have hC_max_pos : 0 < C_max := by dsimp only [C_max]; positivity
    let B : ℝ := max |Real.log (L_min / C_max)| |Real.log L_max|
    refine ⟨B, le_trans (abs_nonneg _) (le_max_left _ _), fun ω ↦ ?_⟩
    have hM_pos : 0 < (profileMartingale f c T n ω 0).re := by
      simpa using profileMartingale_real_pos hf.pos c T n ω 0
    have hC_ub : (normProd f c T n ω 0).re ≤ C_max := by
      have h0_E' : (0 : ℂ) ∈ halfPlaneEPrime := by simp [mem_halfPlaneEPrime]
      have hnb := (normProd_norm_bounds hf T n ω h0_E').2.2
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, norm_normProd_ofReal hf.pos] at hnb
      simpa [C_max] using hnb
    have hM_lb : L_min / C_max ≤ (profileMartingale f c T n ω 0).re := by
      have hinf : L_min ≤ ((T n ω).profileLaplace f ((0 : ℝ) : ℂ)).re := by
        simpa using (Finset.inf'_le (fun t : RecursiveTree n ↦ (t.profileLaplace f 0).re)
          (Finset.mem_univ (T n ω)))
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re]
      exact div_le_div₀ (by simpa using ((T n ω).profileLaplace_real_pos f 0).le) hinf
        (normProd_real_pos hf.pos c T n ω 0) (by simpa using hC_ub)
    have hM_ub : (profileMartingale f c T n ω 0).re ≤ L_max := by
      have hsup : ((T n ω).profileLaplace f ((0 : ℝ) : ℂ)).re ≤ L_max := by
        simpa using (Finset.le_sup' (fun t : RecursiveTree n ↦ (t.profileLaplace f 0).re)
          (Finset.mem_univ (T n ω)))
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, profileMartingale_ofReal_re]
      exact (div_le_self ((T n ω).profileLaplace_real_pos f 0).le
        (one_le_normProd_ofReal_re hf.pos c T n ω 0)).trans hsup
    have hlog_lb : Real.log (L_min / C_max) ≤ μ_log n ω :=
      Real.log_le_log (div_pos hL_min_pos hC_max_pos) hM_lb
    have hlog_ub : μ_log n ω ≤ Real.log L_max := Real.log_le_log hM_pos hM_ub
    have habs_l : |Real.log (L_min / C_max)| ≤ B := le_max_left _ _
    have habs_r : |Real.log L_max| ≤ B := le_max_right _ _
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (L_min / C_max))],
      by linarith [le_abs_self (Real.log L_max)]⟩
  have hμ_sq_int : ∀ n : ℕ, Integrable (fun ω ↦ (μ_log n ω) ^ 2) P := fun n ↦ by
    obtain ⟨B, _, hB⟩ := hμ_bdd n
    refine (MemLp.of_bound
      (((hμ_meas_filt n).pow_const 2).mono ((treeFiltration T).le n)
        le_rfl).stronglyMeasurable.aestronglyMeasurable
      (B ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2
  let ε_erg : ℝ := 1 / (16 * H)
  have hε_erg_pos : 0 < ε_erg := by dsimp only [ε_erg]; positivity
  obtain ⟨C_e, hCe_ge1, hCe⟩ := h_erg.exp_neg_logWeightSum_bounds hε_erg_pos
  have hCe_pos : 0 < C_e := zero_lt_one.trans_le hCe_ge1
  let K_rec : ℝ := 2 * (2 * (C_e * Real.exp ε_erg) ^ 2 + 2 * (1 / c) ^ 2)
  have hK_rec_pos : 0 < K_rec := by dsimp only [K_rec]; positivity
  let u_seq : ℕ → ℕ → ℝ := fun k n ↦ ∫ ω in E_ev k n, (μ_log n ω) ^ 2 ∂P
  have hu_nn : ∀ k n : ℕ, 0 ≤ u_seq k n := fun k n ↦
    setIntegral_nonneg (hE_meas k n) fun ω _ ↦ sq_nonneg _
  have hu_step : ∀ {k n : ℕ}, baseStep c ≤ k → k ≤ n →
      u_seq k (n + 1) ≤
        (1 + K_rec * (n : ℝ) ^ (-(5 / 4 : ℝ))) * u_seq k n +
          K_rec * (n : ℝ) ^ (-(5 / 4 : ℝ)) := fun {k n} hk hkn ↦
    hT.log_martingale_sq_step_le hf hH_pos hCe_pos hCe hk hkn
  have hsum_54 : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ (5 / 4 : ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5 / 4))
    exact h.congr fun j ↦ by push_cast; rfl
  let S_54 : ℝ := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (5 / 4 : ℝ)
  have hu_bdd : ∀ k ≥ baseStep c, ∃ U_k ≥ (0 : ℝ), ∀ n ≥ k, u_seq k n ≤ U_k := fun k hk ↦ by
    have hv_ind : ∀ m : ℕ, 1 + u_seq k (k + m) ≤
        (1 + u_seq k k) * Real.exp (∑ j ∈ Finset.Ico k (k + m),
          K_rec * (j : ℝ) ^ (-(5 / 4 : ℝ))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hkm : k ≤ k + m := Nat.le_add_right k m
        have hst := hu_step hk hkm
        let α_m : ℝ := K_rec * ((k + m : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))
        have hα_nn : 0 ≤ α_m := by dsimp only [α_m]; positivity
        have h1 : 1 + u_seq k (k + (m + 1)) ≤ (1 + α_m) * (1 + u_seq k (k + m)) := by
          rw [← Nat.add_assoc]
          linarith
        calc 1 + u_seq k (k + (m + 1))
            ≤ Real.exp α_m * ((1 + u_seq k k) *
                Real.exp (∑ j ∈ Finset.Ico k (k + m), K_rec * (j : ℝ) ^ (-(5 / 4 : ℝ)))) :=
              h1.trans (mul_le_mul (by linarith [Real.add_one_le_exp α_m]) ih
                (by linarith [hu_nn k (k + m)]) (Real.exp_pos α_m).le)
          _ = (1 + u_seq k k) *
                Real.exp (∑ j ∈ Finset.Ico k (k + (m + 1)),
                  K_rec * (j : ℝ) ^ (-(5 / 4 : ℝ))) := by
              rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hkm, Real.exp_add]
              dsimp only [α_m]; ring
    let U_k : ℝ := (1 + u_seq k k) * Real.exp (K_rec * S_54)
    refine ⟨U_k, by positivity, fun n hkn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hsum_le : ∑ j ∈ Finset.Ico k (k + m), K_rec * (j : ℝ) ^ (-(5 / 4 : ℝ)) ≤ K_rec * S_54 := by
      have hshift : ∑ j ∈ Finset.Ico k (k + m), K_rec * (j : ℝ) ^ (-(5 / 4 : ℝ)) ≤
          ∑ j ∈ Finset.Ico k (k + m), K_rec * (1 / (((j - 1 : ℕ) : ℝ) + 1) ^ (5 / 4 : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (lt_of_lt_of_le (by omega)
          (hf.eight_le_baseStep.trans (hk.trans (Finset.mem_Ico.mp hj).1))).le
        have hj_eq : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
        rw [hj_eq, Real.rpow_neg (Nat.cast_nonneg j), one_div]
      refine hshift.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hK_rec_pos.le
      have hinj : ∀ a ∈ Finset.Ico k (k + m), ∀ b ∈ Finset.Ico k (k + m),
          a - 1 = b - 1 → a = b := fun a ha b hb hab ↦ by
        have ha1 : 1 ≤ a := (lt_of_lt_of_le (by omega)
          (hf.eight_le_baseStep.trans (hk.trans (Finset.mem_Ico.mp ha).1))).le
        have hb1 : 1 ≤ b := (lt_of_lt_of_le (by omega)
          (hf.eight_le_baseStep.trans (hk.trans (Finset.mem_Ico.mp hb).1))).le
        omega
      have himg : (∑ i ∈ Finset.Ico k (k + m), 1 / (((i - 1 : ℕ) : ℝ) + 1) ^ (5 / 4 : ℝ)) =
          ∑ j ∈ (Finset.Ico k (k + m)).image (fun i : ℕ ↦ i - 1),
            1 / ((j : ℝ) + 1) ^ (5 / 4 : ℝ) :=
        (Finset.sum_image (f := fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ (5 / 4 : ℝ))
          (g := fun i : ℕ ↦ i - 1) hinj).symm
      rw [himg]
      exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) hsum_54
    have h := (hv_ind m).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) (by linarith [hu_nn k k]))
    linarith
  let B_ev : ℕ → Set Ω := fun k ↦ ⋂ n ≥ k, A_ev n
  have hB_meas : ∀ k : ℕ, MeasurableSet (B_ev k) := fun k ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ hA_meas n
  have hB_null : ∀ k ≥ baseStep c,
      P (B_ev k ∩ {ω | Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω 0).re)
        Filter.atTop (nhds 0)}) = 0 := fun k hk ↦ by
    obtain ⟨U_k, hUk_nn, hUk⟩ := hu_bdd k hk
    let g_enn : ℕ → Ω → ℝ≥0∞ := fun n ↦
      (B_ev k).indicator fun ω ↦ ENNReal.ofReal ((μ_log n ω) ^ 2)
    have hg_meas : ∀ n : ℕ, AEMeasurable (g_enn n) P := fun n ↦
      (((hμ_meas_filt n).pow_const 2).mono ((treeFiltration T).le n)
        le_rfl).ennreal_ofReal.indicator (hB_meas k) |>.aemeasurable
    have hlint_le : ∀ n ≥ k, ∫⁻ ω, g_enn n ω ∂P ≤ ENNReal.ofReal U_k := fun n hkn ↦ by
      have hsub_BE : B_ev k ⊆ E_ev k n := fun ω hω ↦ by
        simp only [B_ev, E_ev, Set.mem_iInter, Finset.mem_Icc] at hω ⊢
        exact fun i hi ↦ hω i hi.1
      calc ∫⁻ ω, g_enn n ω ∂P
          ≤ ∫⁻ ω, (E_ev k n).indicator
              (fun ω' ↦ ENNReal.ofReal ((μ_log n ω') ^ 2)) ω ∂P :=
            lintegral_mono fun ω ↦ by
              by_cases hω : ω ∈ B_ev k
              · simp [g_enn, Set.indicator_of_mem hω, Set.indicator_of_mem (hsub_BE hω)]
              · simp [g_enn, Set.indicator_of_notMem hω]
        _ = ∫⁻ ω in E_ev k n, ENNReal.ofReal ((μ_log n ω) ^ 2) ∂P :=
            lintegral_indicator (hE_meas k n) _
        _ = ENNReal.ofReal (u_seq k n) :=
            (ofReal_integral_eq_lintegral_ofReal (hμ_sq_int n).integrableOn
              (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal U_k := ENNReal.ofReal_le_ofReal (hUk n hkn)
    have hfatou : ∫⁻ ω, Filter.liminf (fun n ↦ g_enn n ω) Filter.atTop ∂P ≤
        ENNReal.ofReal U_k := by
      refine (lintegral_liminf_le' hg_meas).trans ?_
      exact Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
        obtain ⟨n, hbn, hkn⟩ := (hb.and (Filter.eventually_ge_atTop k)).exists
        exact hbn.trans (hlint_le n hkn)
    let S_bad : Set Ω := B_ev k ∩
      {ω | Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω 0).re) Filter.atTop (nhds 0)}
    have hlim_top : ∀ ω ∈ S_bad, Filter.liminf (fun n ↦ g_enn n ω) Filter.atTop = ⊤ :=
      fun ω ⟨hωB, hω0⟩ ↦ by
        have ht_sq : Filter.Tendsto (fun n ↦ (μ_log n ω) ^ 2) Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop]
          intro B
          let M : ℝ := max B 0 + 1
          have hM_pos : 0 < M := by dsimp only [M]; positivity
          filter_upwards [(tendsto_order.mp hω0).2 (Real.exp (-Real.sqrt M)) (Real.exp_pos _)]
            with n hn_lt
          have hM0_pos : 0 < (profileMartingale f c T n ω 0).re := by
            simpa using profileMartingale_real_pos hf.pos c T n ω 0
          have hlog_lt : μ_log n ω < -Real.sqrt M := by
            dsimp only [μ_log]
            exact (Real.log_lt_log hM0_pos hn_lt).trans_eq (Real.log_exp _)
          have hsqrt_nn : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
          have hsq_ge : M ≤ (μ_log n ω) ^ 2 := by
            nlinarith [Real.sq_sqrt hM_pos.le]
          exact (le_max_left B 0).trans ((by linarith : max B 0 ≤ M).trans hsq_ge)
        have ht_enn : Filter.Tendsto (fun n ↦ g_enn n ω) Filter.atTop (nhds ⊤) := by
          simp only [g_enn, Set.indicator_of_mem hωB]
          exact ENNReal.tendsto_ofReal_atTop.comp ht_sq
        exact ht_enn.liminf_eq
    by_contra hP_ne
    have htop_le : ⊤ ≤ ENNReal.ofReal U_k := by
      calc (⊤ : ℝ≥0∞)
          = ⊤ * P S_bad := (ENNReal.top_mul hP_ne).symm
        _ = ∫⁻ ω, S_bad.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) ω ∂P := by
            have hm_bad : MeasurableSet S_bad := (hB_meas k).inter
              (measurableSet_tendsto (nhds 0) fun n ↦
                Complex.continuous_re.measurable.comp
                  ((hT.measurable_profileMartingale_filtration c n 0).mono
                    ((treeFiltration T).le n) le_rfl))
            rw [lintegral_indicator hm_bad, setLIntegral_const]
        _ ≤ ∫⁻ ω, Filter.liminf (fun n ↦ g_enn n ω) Filter.atTop ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            by_cases hω : ω ∈ S_bad
            · simp [Set.indicator_of_mem hω, hlim_top ω hω]
            · simp [Set.indicator_of_notMem hω]
        _ ≤ ENNReal.ofReal U_k := hfatou
    exact ENNReal.ofReal_ne_top (top_unique htop_le)
  have hae_not_bad : ∀ᵐ ω ∂P, ∀ k ≥ baseStep c,
      ω ∉ B_ev k ∩ {ω' | Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω' 0).re)
        Filter.atTop (nhds 0)} :=
    ae_all_iff.mpr fun k ↦ by
      by_cases hk : baseStep c ≤ k
      · exact ae_iff.mpr (measure_mono_null
          (fun _ hω ↦ by push Not at hω; exact hω.2) (hB_null k hk))
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hk
  have hae_in_B : ∀ᵐ ω ∂P, ∃ k ≥ baseStep c, ω ∈ B_ev k := by
    filter_upwards [hT.ae_eventually_treeDepth_le hf h_erg,
      hT.ae_tendsto_log_profileLaplace_zero hf h_erg] with ω hd hL
    have hev_L : ∀ᶠ (n : ℕ) in Filter.atTop,
        (n : ℝ) ^ (3 / 4 : ℝ) ≤ ((T n ω).profileLaplace f 0).re := by
      filter_upwards [(tendsto_order.mp hL).1 (3 / 4) (by norm_num),
        Filter.eventually_ge_atTop 2] with n hn_gt hn2
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
      have hmul := (lt_div_iff₀ hlog_pos).mp hn_gt
      have hL0_pos : 0 < ((T n ω).profileLaplace f 0).re := by
        simpa using (T n ω).profileLaplace_real_pos f 0
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hL0_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hd.and hev_L)
    refine ⟨max N (baseStep c), le_max_right _ _, ?_⟩
    simp only [B_ev, Set.mem_iInter]
    intro n hn
    exact hN n ((le_max_left N (baseStep c)).trans hn)
  have hae_lim0 := hT.ae_tendsto_profileMartingaleLimit_ofReal hf (x := 0) (by norm_num)
  filter_upwards [hae_in_B, hae_not_bad, hae_lim0] with ω ⟨k, hk, hωB⟩ hnot htend
  have ht_re : Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω 0).re)
      Filter.atTop (nhds (profileMartingaleLimit f c T ω 0).re) :=
    (Complex.continuous_re.tendsto _).comp htend
  have hnn : 0 ≤ (profileMartingaleLimit f c T ω 0).re := by
    simpa using (profileMartingaleLimit_ofReal_im_and_re_nonneg hf.pos c T ω 0).2
  rcases eq_or_lt_of_le hnn with heq | hpos
  · exfalso
    rw [← heq] at ht_re
    exact hnot k hk ⟨hωB, ht_re⟩
  · exact hpos

/-- Lemma 3.7 (`\label{lemme limite non nulle}`): almost surely, $M_\infty(0) > 0$, and the set
of real zeros $\{x \in (-\infty, 1) : M_\infty(x) = 0\}$ is at most countable and consists of
isolated points. -/
theorem ae_countable_isolated_zeros_limit (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, 0 < (profileMartingaleLimit f c T ω 0).re ∧
      let Z : Set ℝ := {x : ℝ | x < 1 ∧ profileMartingaleLimit f c T ω (x : ℂ) = 0}
      0 ∉ Z ∧ Z.Countable ∧ ∀ x ∈ Z, ∃ r > 0, Set.Ioo (x - r) (x + r) ∩ Z = {x} := by
  filter_upwards [hT.ae_pos_profileMartingaleLimit_zero hf h_erg,
    hT.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain hf h_erg]
    with ω hpos ⟨hdiff, _⟩
  have hne0 : profileMartingaleLimit f c T ω 0 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hpos, isolated_and_countable_real_zeros_of_differentiableOn hdiff hne0⟩

end ZeroFreeOrigin

end IsDepthWeightedTreeProcess

end Papers.arxiv_2607_05366
