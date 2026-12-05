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

public import Papers.arxiv_2607_05366.MartingaleIncrements

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Locally Uniform Convergence of the Profile Martingales on Complex Strips

This module completes Section 3.1 of Emmanuel Kammerer (`arXiv:2607.05366v1`), defining the complex
horizontal half-strips $\mathcal{E}_\beta$, their union cone `martingaleDomain`, and the canonical
random limit $M_\infty(z)$ (`profileMartingaleLimit`), and proving Proposition 3.4 (uniform
almost-sure, $L^1$, and $L^p$ convergence of $M_n(z)$ to $M_\infty(z)$ on compact subsets of
$\mathcal{E}_\beta$ with polynomial rate, for every $\beta \in (0, 1 / 2)$) under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2607.05366».stripE`, `Papers.«arxiv-2607.05366».martingaleDomain`:
  open complex half-strips $\mathcal{E}_\beta$ and their union cone $\bigcup_{\beta \in (0, 1/2)}
  \mathcal{E}_\beta$.
* `Papers.«arxiv-2607.05366».profileMartingaleLimit`: canonical random limit $M_\infty(z)$ of the
  martingales $M_n(z)$.
* `IsDepthWeightedTreeProcess.bdd_lp_profileMartingale_on_stripE`,
  `IsDepthWeightedTreeProcess.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain`,
  `IsDepthWeightedTreeProcess.proposition_cv_unif_martingale`:
  uniform $L^p$ boundedness (Eq. (3.7)), global cone holomorphicity, and Proposition 3.4.

## Source correspondence

* Section 3.1, Proposition 3.4 (`depth_weighted_trees.tex`, `\label{prop cv unif martingale}`,
  `\label{eq M n borne dans L p}`, lines 463–519): `stripE`, `martingaleDomain`,
  `profileMartingaleLimit`, `IsDepthWeightedTreeProcess.bdd_lp_profileMartingale_on_stripE`,
  `IsDepthWeightedTreeProcess.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain`,
  `IsDepthWeightedTreeProcess.proposition_cv_unif_martingale`.

## Formalization notes

None (uses the sharp two-sided exponent `martingaleScaledDelta` from `MartingaleIncrements.lean`,
which equals $c \Delta(z) < 0$ on $\mathcal{E}_\beta$).
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

private lemma rpow_add_le_two_rpow_mul_conv {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp.le
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)

/-! ### Strips $\mathcal{E}_\beta$, canonical limit $M_\infty$, and Proposition 3.4 -/

/-- Open complex horizontal half-strip
$\mathcal{E}_\beta = \{z \in \mathbb{C} : \mathrm{Re}(z) < 1 - 2\beta \text{ and }
|\mathrm{Im}(z)| < \beta / 2\}$. -/
def stripE (β : ℝ) : Set ℂ :=
  {z : ℂ | z.re < 1 - 2 * β ∧ |z.im| < β / 2}

theorem stripE_def (β : ℝ) :
    stripE β = {z : ℂ | z.re < 1 - 2 * β ∧ |z.im| < β / 2} := by
  rfl

@[simp, grind =]
theorem mem_stripE {β : ℝ} {z : ℂ} :
    z ∈ stripE β ↔ z.re < 1 - 2 * β ∧ |z.im| < β / 2 :=
  Iff.rfl

/-- `stripE β` is an open subset of `ℂ`. -/
theorem isOpen_stripE (β : ℝ) : IsOpen (stripE β) := by
  rw [stripE_def]
  exact (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

/-- For $\beta > 0$, $\mathcal{E}_\beta \subseteq \mathcal{E}$. -/
theorem stripE_subset_halfPlaneE {β : ℝ} (hβ : 0 < β) : stripE β ⊆ halfPlaneE :=
  fun _ hz ↦ mem_halfPlaneE.mpr (by linarith [(mem_stripE.mp hz).1])

/-- Union domain $\bigcup_{\beta \in (0, 1/2)} \mathcal{E}_\beta \subseteq \mathcal{E}$ containing
the entire real half-line $(-\infty, 1)$ and every local saddle-point strip around any closed
subinterval of $(-\infty, 1)$. -/
def martingaleDomain : Set ℂ :=
  ⋃ β ∈ Set.Ioo (0 : ℝ) (1 / 2), stripE β

theorem martingaleDomain_def :
    martingaleDomain = ⋃ β ∈ Set.Ioo (0 : ℝ) (1 / 2), stripE β := by
  rfl

/-- `martingaleDomain` is open in `ℂ`. -/
theorem isOpen_martingaleDomain : IsOpen martingaleDomain := by
  rw [martingaleDomain_def]
  exact isOpen_biUnion fun β _ ↦ isOpen_stripE β

/-- Inclusion `stripE β ⊆ martingaleDomain` for every `β ∈ (0, 1 / 2)`. -/
theorem stripE_subset_martingaleDomain {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    stripE β ⊆ martingaleDomain :=
  Set.subset_biUnion_of_mem hβ

/-- Inclusion `martingaleDomain ⊆ halfPlaneE`. -/
theorem martingaleDomain_subset_halfPlaneE : martingaleDomain ⊆ halfPlaneE := by
  rw [martingaleDomain_def]
  exact Set.iUnion₂_subset fun β hβ ↦ stripE_subset_halfPlaneE hβ.1

/-- Every real $x < 1$ lies in `martingaleDomain`. -/
theorem ofReal_mem_martingaleDomain {x : ℝ} (hx : x < 1) : (x : ℂ) ∈ martingaleDomain := by
  let β : ℝ := min (1 / 4) ((1 - x) / 4)
  have hβ_pos : 0 < β := lt_min (by norm_num) (by linarith)
  have hβ_lt : β < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine stripE_subset_martingaleDomain ⟨hβ_pos, hβ_lt⟩ ?_
  rw [mem_stripE]
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
  exact ⟨by linarith [min_le_right (1 / 4) ((1 - x) / 4)], half_pos hβ_pos⟩

/-- Every open rectangle `{z : β₁ < z.re < β₂ ∧ |z.im| < η}` with `β₂ < 1` lies inside `stripE β`
for `β = min (1 / 4) ((1 - β₂) / 4) ∈ (0, 1 / 2)` and `η = β / 2 > 0`. -/
theorem exists_stripE_superset_of_lt_one {β₁ β₂ : ℝ} (hβ₂ : β₂ < 1) :
    ∃ β ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ η > 0,
      {z : ℂ | β₁ < z.re ∧ z.re < β₂ ∧ |z.im| < η} ⊆ stripE β := by
  let β : ℝ := min (1 / 4) ((1 - β₂) / 4)
  have hβ_pos : 0 < β := lt_min (by norm_num) (by linarith)
  have hβ_lt : β < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨β, ⟨hβ_pos, hβ_lt⟩, β / 2, half_pos hβ_pos, fun z ⟨_, hz2, hzim⟩ ↦ ?_⟩
  exact mem_stripE.mpr ⟨by linarith [min_le_right (1 / 4) ((1 - β₂) / 4)], hzim⟩

private lemma martingaleDelta_neg_on_stripE {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {z : ℂ} (hz : z ∈ stripE β) :
    martingaleDelta (1 + β / 2) β z < 0 := by
  obtain ⟨hzre, hzim⟩ := mem_stripE.mp hz
  let u : ℝ := β / 2 - β ^ 2 / 2
  have hu_lt1 : u < 1 := by dsimp only [u]; nlinarith [hβ.1, hβ.2]
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt1
  have hexp_u : Real.exp u ≤ 1 / (1 - u) := by
    have h := Real.add_one_le_exp (-u)
    have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 - u ≤ Real.exp (-u))
      (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    exact (le_div_iff₀' h1u_pos).mpr hmul
  have hcos_gt : 1 - β ^ 2 / 8 < Real.cos z.im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have hsq : z.im ^ 2 < (β / 2) ^ 2 := by
      have := pow_lt_pow_left₀ hzim (abs_nonneg z.im) two_ne_zero
      rwa [sq_abs] at this
    linarith
  have hpoly : 1 < (1 - u) * ((1 + β / 2) * (1 - β ^ 2 / 8)) := by
    have hβ_pos : 0 < β := hβ.1
    have hid : (1 - u) * ((1 + β / 2) * (1 - β ^ 2 / 8)) - 1 =
        β ^ 2 * (4 + 8 * β - β ^ 2 - β ^ 3) / 32 := by dsimp only [u]; ring
    have hpos : 0 < 4 + 8 * β - β ^ 2 - β ^ 3 := by
      nlinarith [hβ.1, hβ.2, sq_nonneg β]
    linarith [show 0 < β ^ 2 * (4 + 8 * β - β ^ 2 - β ^ 3) / 32 by positivity]
  have hexp_lt : Real.exp ((β / 2) * z.re + β ^ 2 / 2) < (1 + β / 2) * Real.cos z.im := by
    have harg : (β / 2) * z.re + β ^ 2 / 2 < u := by dsimp only [u]; nlinarith [hβ.1, hzre]
    calc Real.exp ((β / 2) * z.re + β ^ 2 / 2)
        < Real.exp u := Real.exp_lt_exp.mpr harg
      _ ≤ 1 / (1 - u) := hexp_u
      _ < (1 + β / 2) * (1 - β ^ 2 / 8) := (div_lt_iff₀' h1u_pos).mpr hpoly
      _ < (1 + β / 2) * Real.cos z.im :=
          mul_lt_mul_of_pos_left hcos_gt (by linarith [hβ.1])
  rw [martingaleDelta_def]
  have hre_exp : (Complex.exp z).re = Real.exp z.re * Real.cos z.im := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hsplit : Real.exp ((1 + β / 2) * z.re + (1 + β / 2 - 1) * β) =
      Real.exp z.re * Real.exp ((β / 2) * z.re + β ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hre_exp, hsplit]
  nlinarith [Real.exp_pos z.re, hexp_lt]

/-- Canonical random limit $M_\infty(z)$ of the profile martingale sequence $(M_n(z))_{n \ge 0}$,
defined pointwise as $\lim_{n \to \infty} M_n(z)$ wherever $(M_n(z))_n$ is Cauchy and `0`
otherwise. -/
noncomputable def profileMartingaleLimit (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) : ℂ :=
  Set.indicator {w : ℂ | CauchySeq (fun n ↦ profileMartingale f c T n ω w)}
    (fun w ↦ limUnder Filter.atTop (fun n ↦ profileMartingale f c T n ω w)) z

theorem profileMartingaleLimit_def (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) :
    profileMartingaleLimit f c T ω z =
      Set.indicator {w : ℂ | CauchySeq (fun n ↦ profileMartingale f c T n ω w)}
        (fun w ↦ limUnder Filter.atTop (fun n ↦ profileMartingale f c T n ω w)) z := by
  rfl

/-- Whenever `n ↦ profileMartingale f c T n ω z` converges to `L`, `profileMartingaleLimit`
evaluates to `L`. -/
theorem profileMartingaleLimit_eq_of_tendsto {f : ℕ → ℝ} {c : ℝ} {Ω : Type*}
    {T : (k : ℕ) → Ω → RecursiveTree k} {ω : Ω} {z L : ℂ}
    (h : Filter.Tendsto (fun n ↦ profileMartingale f c T n ω z) Filter.atTop (nhds L)) :
    profileMartingaleLimit f c T ω z = L := by
  rw [profileMartingaleLimit_def, Set.indicator_of_mem h.cauchySeq]
  exact h.limUnder_eq

/-- For every real `x : ℝ`, `profileMartingaleLimit` has zero imaginary part, and under positive
weights its real part is nonnegative. -/
theorem profileMartingaleLimit_ofReal_im_and_re_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (x : ℝ) :
    (profileMartingaleLimit f c T ω (x : ℂ)).im = 0 ∧
      0 ≤ (profileMartingaleLimit f c T ω (x : ℂ)).re := by
  rw [profileMartingaleLimit_def]
  by_cases hcau : CauchySeq (fun n ↦ profileMartingale f c T n ω (x : ℂ))
  · rw [Set.indicator_of_mem hcau]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
    rw [hL.limUnder_eq]
    have him : Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω (x : ℂ)).im)
        Filter.atTop (nhds L.im) := (Complex.continuous_im.tendsto L).comp hL
    have hre : Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω (x : ℂ)).re)
        Filter.atTop (nhds L.re) := (Complex.continuous_re.tendsto L).comp hL
    have him0 : Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω (x : ℂ)).im)
        Filter.atTop (nhds 0) := by
      simpa only [profileMartingale_ofReal_im] using tendsto_const_nhds (x := (0 : ℝ))
    exact ⟨tendsto_nhds_unique him him0,
      ge_of_tendsto' hre fun n ↦ (profileMartingale_real_pos hf c T n ω x).le⟩
  · rw [Set.indicator_of_notMem hcau]
    simp

/-- Measurability of `ω ↦ profileMartingaleLimit f c T ω z` for every `z : ℂ`. -/
theorem IsDepthWeightedTreeProcess.measurable_profileMartingaleLimit {f : ℕ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : (k : ℕ) → Ω → RecursiveTree k}
    (hT : IsDepthWeightedTreeProcess f P T) (c : ℝ) (z : ℂ) :
    Measurable (fun ω ↦ profileMartingaleLimit f c T ω z) := by
  have hm_n : ∀ n : ℕ, Measurable (fun ω ↦ profileMartingale f c T n ω z) := fun n ↦
    (hT.measurable_profileMartingale_filtration c n z).mono ((treeFiltration T).le n) le_rfl
  let S : Set Ω := {ω | CauchySeq (fun n ↦ profileMartingale f c T n ω z)}
  have hS_eq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (m : ℕ) (_ : N ≤ m) (n : ℕ) (_ : N ≤ n),
      {ω | dist (profileMartingale f c T m ω z) (profileMartingale f c T n ω z) ≤
        1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [S, Set.mem_ofPred_eq, Metric.cauchySeq_iff, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun hc k ↦ ?_, fun hc ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hc (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).le⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hc k
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans_lt hk⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le ((hm_n m).dist (hm_n n)) measurable_const
  refine measurable_of_tendsto_metrizable (fun N ↦ (hm_n N).indicator hS_meas)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases hω : ω ∈ S
  · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hω
    simpa [Set.indicator_of_mem hω, profileMartingaleLimit_eq_of_tendsto hL] using hL
  · rw [profileMartingaleLimit_def, Set.indicator_of_notMem (show ¬CauchySeq _ from hω)]
    simp [Set.indicator_of_notMem hω]

/-- On the real half-line $(-\infty, 2)$, `profileMartingale f c T n ω (x : ℂ)` converges almost
surely to `profileMartingaleLimit f c T ω (x : ℂ)`. -/
theorem IsDepthWeightedTreeProcess.ae_tendsto_profileMartingaleLimit_ofReal
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) {x : ℝ} (hx : x < 2) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n ↦ profileMartingale f c T n ω (x : ℂ))
      Filter.atTop (nhds (profileMartingaleLimit f c T ω (x : ℂ))) := by
  filter_upwards [hT.ae_tendsto_profileMartingale_ofReal hf hx] with ω ⟨L, _, hL⟩
  rwa [profileMartingaleLimit_eq_of_tendsto hL]

/-- Eq. (3.7) (`\label{eq M n borne dans L p}`): for every $\beta \in (0, 1 / 2)$, compact
$K \subseteq \mathcal{E}_\beta$, and $p \in (1, 1 + \beta / 2]$,
$\sup_{n \ge n_0} \sup_{z \in K} \mathbb{E}[|M_n(z)|^p] < \infty$. -/
theorem IsDepthWeightedTreeProcess.bdd_lp_profileMartingale_on_stripE
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : K ⊆ stripE β) :
    ∀ p ∈ Set.Ioc (1 : ℝ) (1 + β / 2), ∃ B ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ z ∈ K,
      ∫ ω, ‖profileMartingale f c T n ω z‖ ^ p ∂P ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact fun _ _ ↦ ⟨0, le_rfl, fun _ _ z hz ↦ (Set.notMem_empty z hz).elim⟩
  let p₀ : ℝ := 1 + β / 2
  have hp₀ : p₀ ∈ Set.Ioo (1 : ℝ) 2 := ⟨by dsimp only [p₀]; linarith [hβ.1],
    by dsimp only [p₀]; linarith [hβ.2]⟩
  have hε₀ : β ∈ Set.Ioo (0 : ℝ) (2 - p₀) := ⟨hβ.1, by dsimp only [p₀]; linarith [hβ.2]⟩
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀.1
  have hK_E : K ⊆ halfPlaneE := hK_sub.trans (stripE_subset_halfPlaneE hβ.1)
  obtain ⟨B_win, _, hwin⟩ :=
    hT.integral_profileMartingale_window_sub_rpow_le hf h_erg hK hK_E hp₀ hε₀
  obtain ⟨z_max, hz_max, hmax⟩ := hK.exists_isMaxOn hKne
    (continuous_martingaleScaledDelta c p₀ β).continuousOn
  let δ_K : ℝ := -martingaleScaledDelta c p₀ β z_max
  have hδK_pos : 0 < δ_K := by
    have hneg := (martingaleScaledDelta_eq_of_neg (isBoundedWeight_iff.mp hf).1 hf.le_one
      (martingaleDelta_neg_on_stripE hβ (hK_sub hz_max))).2
    dsimp only [δ_K]; linarith
  let C₁ : ℝ := Real.exp B_win
  have hwin_δ : ∀ {m : ℕ}, baseStep c ≤ m → ∀ k ≤ m, ∀ z ∈ K,
      ∫ ω, ‖profileMartingale f c T (m + k) ω z - profileMartingale f c T m ω z‖ ^ p₀ ∂P ≤
        C₁ * (m : ℝ) ^ (-δ_K) := fun {m} hm k hkm z hzK ↦ by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega)
      ((hf.eight_le_baseStep).trans hm))
    have hlog_ge : 0 ≤ Real.log (m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (one_le_baseStep c).trans hm)
    have hsc_le : martingaleScaledDelta c p₀ β z ≤ -δ_K := by
      dsimp only [δ_K]; linarith [isMaxOn_iff.mp hmax z hzK]
    calc ∫ ω, ‖profileMartingale f c T (m + k) ω z - profileMartingale f c T m ω z‖ ^ p₀ ∂P
        ≤ Real.exp (martingaleScaledDelta c p₀ β z * Real.log (m : ℝ) + B_win) :=
          hwin hm k hkm z hzK
      _ ≤ Real.exp ((-δ_K) * Real.log (m : ℝ) + B_win) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = C₁ * (m : ℝ) ^ (-δ_K) := by
          dsimp only [C₁]
          rw [add_comm, Real.exp_add, Real.rpow_def_of_pos hm_pos, mul_comm (Real.log (m : ℝ))]
  let n₀ := baseStep c
  have hn₀_pos : 1 ≤ n₀ := one_le_baseStep c
  let G_sub : Filtration ℕ ‹MeasurableSpace Ω› :=
    { seq j := treeFiltration T (n₀ * 2 ^ j)
      mono' i j hij := (treeFiltration T).mono
        (Nat.mul_le_mul_left n₀ (Nat.pow_le_pow_right (by norm_num) hij))
      le' j := (treeFiltration T).le (n₀ * 2 ^ j) }
  have hdyadic_bdd : ∀ J : ℕ, ∀ z ∈ K,
      ∫ ω, ‖profileMartingale f c T (n₀ * 2 ^ J) ω z -
          profileMartingale f c T n₀ ω z‖ ^ p₀ ∂P ≤
        (2 : ℝ) ^ p₀ * C₁ * (∑' j : ℕ, ((2 : ℝ) ^ (-δ_K)) ^ j) := fun J z hzK ↦ by
    have hz' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime (hK_E hzK)
    have hbig := ProbabilityTheory.integral_complex_martingale_sub_rpow_le
      (𝒢 := G_sub) (M := fun j ω ↦ profileMartingale f c T (n₀ * 2 ^ j) ω z)
      hp₀.1 hp₀.2.le 0 J
      (fun j _ ↦ ⟨hT.stronglyMeasurable_profileMartingale_filtration c (n₀ * 2 ^ j) z,
        hT.memLp_profileMartingale hf (n₀ * 2 ^ j) hz' (ENNReal.ofReal p₀)⟩)
      (fun j _ ↦ by
        have hle1 : n₀ ≤ n₀ * 2 ^ j :=
          Nat.le_mul_of_pos_right n₀ (Nat.two_pow_pos j)
        have hle2 : n₀ * 2 ^ j ≤ n₀ * 2 ^ (j + 1) :=
          Nat.mul_le_mul_left n₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
        have hsub := condExp_sub (hT.integrable_profileMartingale hf (n₀ * 2 ^ (j + 1)) hz')
          (hT.integrable_profileMartingale hf (n₀ * 2 ^ j) hz') (G_sub j)
        have hself := condExp_of_stronglyMeasurable (G_sub.le j)
          (hT.stronglyMeasurable_profileMartingale_filtration c (n₀ * 2 ^ j) z)
          (hT.integrable_profileMartingale hf (n₀ * 2 ^ j) hz')
        filter_upwards [hsub, hT.condExp_profileMartingale_of_le hf hz' hle1 hle2] with ω h1 h2
        change (P[(fun ω ↦ profileMartingale f c T (n₀ * 2 ^ (j + 1)) ω z) -
            (fun ω ↦ profileMartingale f c T (n₀ * 2 ^ j) ω z) | G_sub j]) ω = 0
        rw [h1, Pi.sub_apply, h2, hself]
        exact sub_self _)
    simp only [zero_add, pow_zero, mul_one] at hbig
    have hr_lt1 : (2 : ℝ) ^ (-δ_K) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδK_pos)
    have hsum_geom : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (-δ_K)) ^ j) :=
      summable_geometric_of_lt_one (by positivity) hr_lt1
    have hstep_j : ∀ j ∈ Finset.range J,
        ∫ ω, ‖profileMartingale f c T (n₀ * 2 ^ (j + 1)) ω z -
            profileMartingale f c T (n₀ * 2 ^ j) ω z‖ ^ p₀ ∂P ≤
          C₁ * ((2 : ℝ) ^ (-δ_K)) ^ j := fun j _ ↦ by
      have h2j : n₀ * 2 ^ (j + 1) = n₀ * 2 ^ j + n₀ * 2 ^ j := by rw [pow_succ]; ring
      have hle_n0 : n₀ ≤ n₀ * 2 ^ j := Nat.le_mul_of_pos_right n₀ (Nat.two_pow_pos j)
      rw [h2j]
      refine (hwin_δ hle_n0 (n₀ * 2 ^ j) le_rfl z hzK).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [C₁]; positivity)
      have hcast_ge : ((2 ^ j : ℕ) : ℝ) ≤ ((n₀ * 2 ^ j : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (2 ^ j) hn₀_pos
      calc ((n₀ * 2 ^ j : ℕ) : ℝ) ^ (-δ_K)
          ≤ ((2 ^ j : ℕ) : ℝ) ^ (-δ_K) :=
            Real.rpow_le_rpow_of_nonpos (by exact_mod_cast Nat.two_pow_pos j) hcast_ge
              (neg_nonpos.mpr hδK_pos.le)
        _ = ((2 : ℝ) ^ (-δ_K)) ^ j := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ), Real.rpow_mul zero_le_two,
              Real.rpow_natCast]
    calc ∫ ω, ‖profileMartingale f c T (n₀ * 2 ^ J) ω z -
            profileMartingale f c T n₀ ω z‖ ^ p₀ ∂P
        ≤ (2 : ℝ) ^ p₀ * ∑ j ∈ Finset.range J, C₁ * ((2 : ℝ) ^ (-δ_K)) ^ j :=
          hbig.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_j) (by positivity))
      _ = (2 : ℝ) ^ p₀ * C₁ * ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-δ_K)) ^ j := by
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ (2 : ℝ) ^ p₀ * C₁ * ∑' j : ℕ, ((2 : ℝ) ^ (-δ_K)) ^ j :=
          mul_le_mul_of_nonneg_left
            (hsum_geom.sum_le_tsum (Finset.range J) fun _ _ ↦ by positivity) (by positivity)
  let M0_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun t : RecursiveTree n₀ ↦
    (∑ v : Fin (n₀ + 1), Real.exp ((t.depth v : ℝ) - logWeightSum f (t.depth v))) ^ p₀
  have hM0_nn : 0 ≤ M0_sup := le_trans (by positivity)
    (Finset.le_sup' (fun t : RecursiveTree n₀ ↦
      (∑ v : Fin (n₀ + 1), Real.exp ((t.depth v : ℝ) - logWeightSum f (t.depth v))) ^ p₀)
      (Finset.mem_univ (default : RecursiveTree n₀)))
  let B₀ : ℝ := (2 : ℝ) ^ p₀ * C₁ + (4 : ℝ) ^ p₀ *
    ((2 : ℝ) ^ p₀ * C₁ * (∑' j : ℕ, ((2 : ℝ) ^ (-δ_K)) ^ j) + M0_sup)
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp only [B₀, C₁]
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity)
        (tsum_nonneg fun _ ↦ by positivity)) hM0_nn))
  have hp₀_all : ∀ n ≥ n₀, ∀ z ∈ K,
      ∫ ω, ‖profileMartingale f c T n ω z‖ ^ p₀ ∂P ≤ B₀ := fun n hn z hzK ↦ by
    have hz : z ∈ halfPlaneE := hK_E hzK
    have hz' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime hz
    let J : ℕ := Nat.log 2 (n / n₀)
    have hdiv_pos : 1 ≤ n / n₀ := Nat.div_pos hn hn₀_pos
    have h2J_le : n₀ * 2 ^ J ≤ n :=
      (Nat.mul_le_mul_left n₀ (Nat.pow_log_le_self 2 (by omega))).trans (Nat.mul_div_le n n₀)
    have hn_lt_2J1 : n < n₀ * 2 ^ (J + 1) := by
      by_contra hge; push Not at hge
      have hdiv_ge : 2 ^ (J + 1) ≤ n / n₀ :=
        (Nat.le_div_iff_mul_le hn₀_pos).mpr (by rwa [mul_comm])
      exact (Nat.lt_pow_succ_log_self one_lt_two (n / n₀)).not_ge hdiv_ge
    let m := n₀ * 2 ^ J
    let k := n - m
    have hmk : m + k = n := Nat.add_sub_of_le h2J_le
    have hkm : k ≤ m := by rw [pow_succ, ← Nat.mul_assoc] at hn_lt_2J1; dsimp only [k, m]; omega
    have hm_ge : n₀ ≤ m := Nat.le_mul_of_pos_right n₀ (Nat.two_pow_pos J)
    have hint_pow : ∀ r : ℕ, Integrable (fun ω ↦ ‖profileMartingale f c T r ω z‖ ^ p₀) P :=
      fun r ↦ by
        have hlp := hT.memLp_profileMartingale hf r hz' (ENNReal.ofReal p₀)
        refine ⟨(hlp.aestronglyMeasurable.norm.aemeasurable.pow_const p₀).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
          (ENNReal.ofReal_pos.mpr hp₀_pos).ne' ENNReal.ofReal_ne_top hlp.aestronglyMeasurable).mp
          hlp.eLpNorm_lt_top
        rw [ENNReal.toReal_ofReal hp₀_pos.le] at hlt
        refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀_pos.le, ofReal_norm]
    have hint_diff : ∀ r s : ℕ, Integrable
        (fun ω ↦ ‖profileMartingale f c T r ω z - profileMartingale f c T s ω z‖ ^ p₀) P :=
      fun r s ↦ by
        have hlp := (hT.memLp_profileMartingale hf r hz' (ENNReal.ofReal p₀)).sub
          (hT.memLp_profileMartingale hf s hz' (ENNReal.ofReal p₀))
        refine ⟨(hlp.aestronglyMeasurable.norm.aemeasurable.pow_const p₀).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
          (ENNReal.ofReal_pos.mpr hp₀_pos).ne' ENNReal.ofReal_ne_top hlp.aestronglyMeasurable).mp
          hlp.eLpNorm_lt_top
        rw [ENNReal.toReal_ofReal hp₀_pos.le] at hlt
        refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
        simp only [Pi.sub_apply]
        rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀_pos.le, ofReal_norm]
    have hpt_split : ∀ ω : Ω, ‖profileMartingale f c T n ω z‖ ^ p₀ ≤
        (2 : ℝ) ^ p₀ * ‖profileMartingale f c T (m + k) ω z - profileMartingale f c T m ω z‖ ^ p₀ +
        (4 : ℝ) ^ p₀ * (‖profileMartingale f c T m ω z - profileMartingale f c T n₀ ω z‖ ^ p₀ +
          ‖profileMartingale f c T n₀ ω z‖ ^ p₀) := fun ω ↦ by
      rw [← hmk]
      have h1 : ‖profileMartingale f c T (m + k) ω z‖ ≤
          ‖profileMartingale f c T (m + k) ω z - profileMartingale f c T m ω z‖ +
            ‖profileMartingale f c T m ω z‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (profileMartingale f c T (m + k) ω z - profileMartingale f c T m ω z)
          (profileMartingale f c T m ω z)
      have h2 : ‖profileMartingale f c T m ω z‖ ≤
          ‖profileMartingale f c T m ω z - profileMartingale f c T n₀ ω z‖ +
            ‖profileMartingale f c T n₀ ω z‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (profileMartingale f c T m ω z - profileMartingale f c T n₀ ω z)
          (profileMartingale f c T n₀ ω z)
      have hr1 := (Real.rpow_le_rpow (norm_nonneg _) h1 hp₀_pos.le).trans
        (rpow_add_le_two_rpow_mul_conv (norm_nonneg _) (norm_nonneg _) hp₀_pos)
      have hr2 := (Real.rpow_le_rpow (norm_nonneg _) h2 hp₀_pos.le).trans
        (rpow_add_le_two_rpow_mul_conv (norm_nonneg _) (norm_nonneg _) hp₀_pos)
      rw [mul_add] at hr1
      have h4 : (2 : ℝ) ^ p₀ * (2 : ℝ) ^ p₀ = (4 : ℝ) ^ p₀ := by
        rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
      calc ‖profileMartingale f c T (m + k) ω z‖ ^ p₀
          ≤ (2 : ℝ) ^ p₀ *
              ‖profileMartingale f c T (m + k) ω z - profileMartingale f c T m ω z‖ ^ p₀ +
            (2 : ℝ) ^ p₀ * ((2 : ℝ) ^ p₀ *
              (‖profileMartingale f c T m ω z - profileMartingale f c T n₀ ω z‖ ^ p₀ +
                ‖profileMartingale f c T n₀ ω z‖ ^ p₀)) :=
            hr1.trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hr2 (Real.rpow_nonneg zero_le_two p₀)))
        _ = _ := by rw [← mul_assoc, h4]
    have h_m_le1 : (m : ℝ) ^ (-δ_K) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn₀_pos.trans hm_ge)
        (neg_nonpos.mpr hδK_pos.le)
    have hM0_int_le : ∫ ω, ‖profileMartingale f c T n₀ ω z‖ ^ p₀ ∂P ≤ M0_sup := by
      calc ∫ ω, ‖profileMartingale f c T n₀ ω z‖ ^ p₀ ∂P
          ≤ ∫ _ω, M0_sup ∂P := by
            refine integral_mono (hint_pow n₀) (integrable_const M0_sup) fun ω ↦ ?_
            rw [profileMartingale_baseStep]
            have hL := (T n₀ ω).norm_profileLaplace_le_ofReal_re f z
            rw [RecursiveTree.profileLaplace_ofReal_re] at hL
            refine (Real.rpow_le_rpow (norm_nonneg _) (hL.trans ?_) hp₀_pos.le).trans
              (Finset.le_sup' (fun t : RecursiveTree n₀ ↦
                (∑ v : Fin (n₀ + 1), Real.exp ((t.depth v : ℝ) - logWeightSum f (t.depth v))) ^ p₀)
                (Finset.mem_univ (T n₀ ω)))
            refine Finset.sum_le_sum fun v _ ↦ Real.exp_le_exp.mpr ?_
            nlinarith [mem_halfPlaneE.mp hz, show (0 : ℝ) ≤ (T n₀ ω).depth v from Nat.cast_nonneg _]
        _ = M0_sup := by simp
    have hsum_int : Integrable (fun ω ↦
        ‖profileMartingale f c T m ω z - profileMartingale f c T n₀ ω z‖ ^ p₀ +
          ‖profileMartingale f c T n₀ ω z‖ ^ p₀) P := (hint_diff m n₀).add (hint_pow n₀)
    have hmono := integral_mono (hint_pow n)
      (((hint_diff (m + k) m).const_mul ((2 : ℝ) ^ p₀)).add
        (hsum_int.const_mul ((4 : ℝ) ^ p₀))) hpt_split
    simp only [Pi.add_apply] at hmono
    rw [integral_add ((hint_diff (m + k) m).const_mul _) (hsum_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_add (hint_diff m n₀) (hint_pow n₀)] at hmono
    have ht1 : ∫ ω, ‖profileMartingale f c T (m + k) ω z -
        profileMartingale f c T m ω z‖ ^ p₀ ∂P ≤ C₁ :=
      (hwin_δ hm_ge k hkm z hzK).trans (mul_le_of_le_one_right (by dsimp only [C₁]; positivity)
        h_m_le1)
    have ht2 := hdyadic_bdd J z hzK
    have hp2_pos : (0 : ℝ) ≤ (2 : ℝ) ^ p₀ := by positivity
    have hp4_pos : (0 : ℝ) ≤ (4 : ℝ) ^ p₀ := by positivity
    dsimp only [B₀]
    nlinarith
  intro p hp
  refine ⟨1 + B₀, by linarith, fun n hn z hzK ↦ ?_⟩
  have hz' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime (hK_E hzK)
  have hp_pos : 0 < p := zero_lt_one.trans hp.1
  have hint_p : Integrable (fun ω ↦ ‖profileMartingale f c T n ω z‖ ^ p) P := by
    have hlp := hT.memLp_profileMartingale hf n hz' (ENNReal.ofReal p)
    refine ⟨(hlp.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hlp.aestronglyMeasurable).mp
      hlp.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp_pos.le] at hlt
    refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  have hint_p0 : Integrable (fun ω ↦ ‖profileMartingale f c T n ω z‖ ^ p₀) P := by
    have hlp := hT.memLp_profileMartingale hf n hz' (ENNReal.ofReal p₀)
    refine ⟨(hlp.aestronglyMeasurable.norm.aemeasurable.pow_const p₀).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp₀_pos).ne' ENNReal.ofReal_ne_top hlp.aestronglyMeasurable).mp
      hlp.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp₀_pos.le] at hlt
    refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀_pos.le, ofReal_norm]
  have hmono := integral_mono hint_p ((integrable_const (1 : ℝ)).add hint_p0) fun ω ↦ by
    dsimp only [Pi.add_apply]
    rcases le_or_gt ‖profileMartingale f c T n ω z‖ 1 with hle | hgt
    · linarith [Real.rpow_le_one (norm_nonneg _) hle hp_pos.le,
        Real.rpow_nonneg (norm_nonneg (profileMartingale f c T n ω z)) p₀]
    · linarith [Real.rpow_le_rpow_of_exponent_le hgt.le hp.2]
  simp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const (1 : ℝ)) hint_p0, integral_const, probReal_univ, one_smul]
    at hmono
  linarith [hp₀_all n hn z hzK]

private lemma stripE_holomorphic_limit_aux
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (∀ z ∈ stripE β, Integrable (fun ω ↦ profileMartingaleLimit f c T ω z) P) ∧
      (∀ᵐ ω ∂P, DifferentiableOn ℂ (profileMartingaleLimit f c T ω) (stripE β) ∧
        ∀ K ⊆ stripE β, IsCompact K →
          TendstoUniformlyOn (fun n z ↦ profileMartingale f c T n ω z)
            (profileMartingaleLimit f c T ω) Filter.atTop K) ∧
      (∀ K ⊆ stripE β, IsCompact K →
        TendstoUniformlyOn
          (fun n z ↦ ∫ ω, ‖profileMartingale f c T n ω z -
              profileMartingaleLimit f c T ω z‖ ∂P) 0 Filter.atTop K ∧
        ∃ ε > (0 : ℝ),
          (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ baseStep c, ∀ z ∈ K,
            (n : ℝ) ^ ε * ‖profileMartingale f c T n ω z -
                profileMartingaleLimit f c T ω z‖ ≤ C) ∧
          (∃ C ≥ 0, ∀ n ≥ baseStep c, ∀ z ∈ K,
            (n : ℝ) ^ ε * (∫ ω, ‖profileMartingale f c T n ω z -
                profileMartingaleLimit f c T ω z‖ ∂P) ≤ C)) := by
  let q : ℝ := 1 + β / 2
  have hq_Ioo : q ∈ Set.Ioo (1 : ℝ) 2 := ⟨by dsimp only [q]; linarith [hβ.1],
    by dsimp only [q]; linarith [hβ.2]⟩
  have hε_Ioo : β ∈ Set.Ioo (0 : ℝ) (2 - q) := ⟨hβ.1, by dsimp only [q]; linarith [hβ.2]⟩
  let α : ℂ → ℝ := fun z ↦ martingaleScaledDelta c q β z / (2 * q)
  let δ : ℂ → ℝ := fun z ↦ -martingaleScaledDelta c q β z / 2
  have hα_cont : ContinuousOn α (stripE β) :=
    ((continuous_martingaleScaledDelta c q β).div_const (2 * q)).continuousOn
  have hδ_cont : ContinuousOn δ (stripE β) :=
    ((continuous_martingaleScaledDelta c q β).neg.div_const 2).continuousOn
  have h_neg : ∀ z ∈ stripE β, martingaleScaledDelta c q β z < 0 := fun z hz ↦
    (martingaleScaledDelta_eq_of_neg (isBoundedWeight_iff.mp hf).1 hf.le_one
      (martingaleDelta_neg_on_stripE hβ hz)).2
  have hδ_pos : ∀ z ∈ stripE β, 0 < δ z := fun z hz ↦ by
    dsimp only [δ]; linarith [h_neg z hz]
  have hα_np : ∀ z ∈ stripE β, α z ≤ 0 := fun z hz ↦ by
    dsimp only [α]
    exact div_nonpos_of_nonpos_of_nonneg (h_neg z hz).le (by linarith [hq_Ioo.1])
  have hDyadic : ∀ K ⊆ stripE β, IsCompact K → ∃ C ≥ 0, ∀ n ≥ baseStep c, ∀ z ∈ K,
      ∫ ω, ‖profileMartingale f c T (2 * n) ω z - profileMartingale f c T n ω z‖ ^ q ∂P ≤
        C * (n : ℝ) ^ (α z * q - δ z) := fun K hK_sub hK ↦ by
    obtain ⟨B, _, hwin⟩ := hT.integral_profileMartingale_window_sub_rpow_le hf h_erg hK
      (hK_sub.trans (stripE_subset_halfPlaneE hβ.1)) hq_Ioo hε_Ioo
    refine ⟨Real.exp B, (Real.exp_pos B).le, fun n hn z hzK ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega)
      ((hf.eight_le_baseStep).trans hn))
    have h2n : 2 * n = n + n := Nat.two_mul n
    rw [h2n]
    refine (hwin hn n le_rfl z hzK).trans_eq ?_
    have hexp_eq : α z * q - δ z = martingaleScaledDelta c q β z := by
      dsimp only [α, δ]
      have hq_ne : q ≠ 0 := (zero_lt_one.trans hq_Ioo.1).ne'
      field_simp [hq_ne]; ring
    rw [hexp_eq, add_comm, Real.exp_add, Real.rpow_def_of_pos hn_pos,
      mul_comm (Real.log (n : ℝ))]
  obtain ⟨M_inf, hHol_inf, hMI_inf, hae_unif, hK_prop⟩ :=
    holomorphic_martingale_limit_lemma (one_le_baseStep c) (isOpen_stripE β)
      (fun n _ ω ↦ (differentiableOn_profileMartingale hf T n ω).mono
        ((stripE_subset_halfPlaneE hβ.1).trans halfPlaneE_subset_halfPlaneEPrime))
      (fun z _ n _ ↦ hT.stronglyMeasurable_profileMartingale_filtration c n z)
      (fun z hz n _ ↦ hT.memLp_profileMartingale hf n
        (halfPlaneE_subset_halfPlaneEPrime (stripE_subset_halfPlaneE hβ.1 hz))
        (ENNReal.ofReal q))
      (fun z hz n hn ↦ hT.condExp_profileMartingale_succ hf
        (halfPlaneE_subset_halfPlaneEPrime (stripE_subset_halfPlaneE hβ.1 hz)) hn)
      hq_Ioo.1 hα_cont hδ_cont hδ_pos hDyadic hα_np
  have hae_eq_on : ∀ᵐ ω ∂P, Set.EqOn (profileMartingaleLimit f c T ω) (M_inf ω) (stripE β) := by
    filter_upwards [hae_unif] with ω hω z hz
    have hunif := hω {z} (Set.singleton_subset_iff.mpr hz) isCompact_singleton
    exact profileMartingaleLimit_eq_of_tendsto (hunif.tendsto_at (Set.mem_singleton z))
  refine ⟨fun z hz ↦ (hMI_inf z hz).2.congr (hae_eq_on.mono fun ω hω ↦ (hω hz).symm), ?_, ?_⟩
  · filter_upwards [hae_unif, hae_eq_on] with ω hω heq
    exact ⟨(hHol_inf ω).congr heq, fun K hK_sub hK ↦
      (hω K hK_sub hK).congr_right (heq.mono hK_sub).symm⟩
  · intro K hK_sub hK
    obtain ⟨hL1_u, ε, hε_pos, hae_rate, C_L1, hC_L1_nn, hL1_rate⟩ := hK_prop K hK_sub hK
    have hL1_eq : ∀ n : ℕ, ∀ z ∈ K,
        ∫ ω, ‖profileMartingale f c T n ω z - profileMartingaleLimit f c T ω z‖ ∂P =
          ∫ ω, ‖profileMartingale f c T n ω z - M_inf ω z‖ ∂P := fun n z hzK ↦
      integral_congr_ae (hae_eq_on.mono fun ω hω ↦ by dsimp only; rw [hω (hK_sub hzK)])
    refine ⟨hL1_u.congr (Filter.Eventually.of_forall fun n z hzK ↦ (hL1_eq n z hzK).symm),
      ε, hε_pos, ?_, C_L1, hC_L1_nn, fun n hn z hzK ↦ ?_⟩
    · filter_upwards [hae_rate, hae_eq_on] with ω ⟨C, hC_nn, hC⟩ heq
      refine ⟨C, hC_nn, fun n hn z hzK ↦ ?_⟩
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (one_le_baseStep c).trans hn
      have hα_le : α z ≤ 0 := hα_np z (hK_sub hzK)
      rw [heq (hK_sub hzK)]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (norm_nonneg _)).trans
        (hC n hn z hzK)
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (one_le_baseStep c).trans hn
      have hα_le : α z ≤ 0 := hα_np z (hK_sub hzK)
      rw [hL1_eq n z hzK]
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
        (integral_nonneg fun ω ↦ norm_nonneg _)).trans (hL1_rate n hn z hzK)

/-- Almost-sure global holomorphicity and locally uniform convergence of `profileMartingale` to
`profileMartingaleLimit` across the entire open cone `martingaleDomain = ⋃_{β ∈ (0, 1/2)} ℰ_β`. -/
theorem IsDepthWeightedTreeProcess.ae_differentiableOn_and_tendstoUniformlyOn_martingaleDomain
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∀ᵐ ω ∂P, DifferentiableOn ℂ (profileMartingaleLimit f c T ω) martingaleDomain ∧
      ∀ K ⊆ martingaleDomain, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ profileMartingale f c T n ω z)
          (profileMartingaleLimit f c T ω) Filter.atTop K := by
  let Q_idx := {q : ℚ // (0 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 / 2}
  have hae_all : ∀ᵐ ω ∂P, ∀ q : Q_idx,
      DifferentiableOn ℂ (profileMartingaleLimit f c T ω) (stripE (q : ℝ)) ∧
        ∀ K ⊆ stripE (q : ℝ), IsCompact K →
          TendstoUniformlyOn (fun n z ↦ profileMartingale f c T n ω z)
            (profileMartingaleLimit f c T ω) Filter.atTop K :=
    ae_all_iff.mpr fun q ↦ (stripE_holomorphic_limit_aux hT hf h_erg q.2).2.1
  have hcover_rat : martingaleDomain = ⋃ q : Q_idx, stripE (q : ℝ) := by
    ext z
    simp only [martingaleDomain_def, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨β, hβ, hz⟩ ↦ ?_, fun ⟨q, hz⟩ ↦ ⟨(q : ℝ), q.2, hz⟩⟩
    obtain ⟨hzre, hzim⟩ := mem_stripE.mp hz
    let lo : ℝ := max 0 (2 * |z.im|)
    let hi : ℝ := min (1 / 2) ((1 - z.re) / 2)
    have hlt : lo < hi := by
      dsimp only [lo, hi]
      exact max_lt (lt_min (by norm_num) (by linarith [hβ.1]))
        (lt_min (by linarith [hβ.2]) (by linarith [hβ.1]))
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt
    have hq_pos : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq_lo
    have hq_lt : (q : ℝ) < 1 / 2 := hq_hi.trans_le (min_le_left _ _)
    refine ⟨⟨q, hq_pos, hq_lt⟩, mem_stripE.mpr ⟨?_, ?_⟩⟩
    · linarith [hq_hi.trans_le (min_le_right _ _)]
    · linarith [(le_max_right _ _).trans_lt hq_lo]
  filter_upwards [hae_all] with ω hω
  have hdiff : DifferentiableOn ℂ (profileMartingaleLimit f c T ω) martingaleDomain := by
    intro z hz
    rw [hcover_rat, Set.mem_iUnion] at hz
    obtain ⟨q, hzq⟩ := hz
    exact ((hω q).1.differentiableAt
      ((isOpen_stripE (q : ℝ)).mem_nhds hzq)).differentiableWithinAt
  refine ⟨hdiff, fun K hK_sub hK ↦ ?_⟩
  have hball : ∀ z : K, ∃ r > 0, ∃ q : Q_idx, Metric.closedBall z.1 r ⊆ stripE (q : ℝ) :=
    fun z ↦ by
      have hz := hK_sub z.2
      rw [hcover_rat, Set.mem_iUnion] at hz
      obtain ⟨q, hzq⟩ := hz
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_stripE (q : ℝ)).mem_nhds hzq)
      exact ⟨r, hr_pos, q, hr_sub⟩
  choose r_z hr_pos q_z hr_sub using hball
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun z : K ↦ Metric.ball z.1 (r_z z))
    (fun _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev_F : ∀ᶠ n in Filter.atTop, ∀ x ∈ F, ∀ w ∈ Metric.closedBall x.1 (r_z x),
      dist (profileMartingaleLimit f c T ω w) (profileMartingale f c T n ω w) < ε :=
    (Filter.eventually_all_finset F).mpr fun x _ ↦
      Metric.tendstoUniformlyOn_iff.mp
        ((hω (q_z x)).2 _ (hr_sub x) (isCompact_closedBall x.1 (r_z x))) ε hε
  filter_upwards [hev_F] with n hn w hwK
  obtain ⟨x, hxF, hwx⟩ := Set.mem_iUnion₂.mp (hF_cov hwK)
  exact hn x hxF w (Metric.ball_subset_closedBall hwx)

/-- Proposition 3.4 (`\label{prop cv unif martingale}` and `\label{eq M n borne dans L p}`):
for $\beta_0 = 1 / 2 > 0$ and every $\beta \in (0, \beta_0)$, the profile martingales $M_n(z)$
converge uniformly almost surely and in $L^1$ on each compact subset $K \subseteq \mathcal{E}_\beta$
to the canonical random analytic function `profileMartingaleLimit`, with polynomial convergence
rate $O(n^{-\varepsilon})$ a.s. and in $L^1$, and uniform $L^p$ boundedness for
$p \in (1, 1 + \beta / 2]$. -/
theorem IsDepthWeightedTreeProcess.proposition_cv_unif_martingale
    {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : (k : ℕ) → Ω → RecursiveTree k} (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0) :
    ∃ β₀ > (0 : ℝ), ∀ β ∈ Set.Ioo (0 : ℝ) β₀,
      (∀ z ∈ stripE β, Integrable (fun ω ↦ profileMartingaleLimit f c T ω z) P) ∧
      (∀ᵐ ω ∂P, DifferentiableOn ℂ (profileMartingaleLimit f c T ω) (stripE β) ∧
        ∀ K ⊆ stripE β, IsCompact K →
          TendstoUniformlyOn (fun n z ↦ profileMartingale f c T n ω z)
            (profileMartingaleLimit f c T ω) Filter.atTop K) ∧
      (∀ K ⊆ stripE β, IsCompact K →
        TendstoUniformlyOn
          (fun n z ↦ ∫ ω, ‖profileMartingale f c T n ω z -
              profileMartingaleLimit f c T ω z‖ ∂P) 0 Filter.atTop K ∧
        (∃ ε > (0 : ℝ),
          (∀ᵐ ω ∂P, ∃ C ≥ 0, ∀ n ≥ baseStep c, ∀ z ∈ K,
            (n : ℝ) ^ ε * ‖profileMartingale f c T n ω z -
                profileMartingaleLimit f c T ω z‖ ≤ C) ∧
          (∃ C ≥ 0, ∀ n ≥ baseStep c, ∀ z ∈ K,
            (n : ℝ) ^ ε * (∫ ω, ‖profileMartingale f c T n ω z -
                profileMartingaleLimit f c T ω z‖ ∂P) ≤ C)) ∧
        (∃ p₀ > 1, ∀ p ∈ Set.Ioc (1 : ℝ) p₀, ∃ B ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ z ∈ K,
          ∫ ω, ‖profileMartingale f c T n ω z‖ ^ p ∂P ≤ B)) := by
  refine ⟨1 / 2, by norm_num, fun β hβ ↦ ?_⟩
  obtain ⟨hInt, hae, hK⟩ := stripE_holomorphic_limit_aux hT hf h_erg hβ
  refine ⟨hInt, hae, fun K hK_sub hKc ↦ ?_⟩
  obtain ⟨hL1, hrate⟩ := hK K hK_sub hKc
  exact ⟨hL1, hrate, 1 + β / 2, by linarith [hβ.1],
    hT.bdd_lp_profileMartingale_on_stripE hf h_erg hβ hKc hK_sub⟩

end Papers.arxiv_2607_05366
