module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_02933.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2608_02933.ScalarOneSided
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth Cubic and May Grazing Scalar Benchmarks

Exact analytical and applied one-dimensional benchmarks for continuous and sampled attractor
intensities in `arXiv:2608.02933v1` (*From Flows to Maps: Sampling Laws for Attractor Intensity
and Bounded-Noise Escape*), proved under standard Lean axioms:

1. **Smooth scalar cubic benchmark** ($\dot{x} = x - x^3$): explicit global forward flow
   $\phi^t(x) = x e^t / \sqrt{1 + x^2 (e^{2 t} - 1)}$, attractor $\{1\}$ with basin $(0, \infty)$,
   exact continuous intensity $\mu(\{1\}) = 2 / (3 \sqrt{3})$ uniquely maximized at $1 / \sqrt{3}$,
   localization contrast $|f'(2 / \sqrt{3})| = 3$ versus $\mathrm{Lip}_{[0, 1]}(f) = 2$, exact
   sampled intensity $\mu_h(\{1\}) = (e^{2 h / 3} - 1)^{3 / 2} / (e^{2 h} - 1)^{1 / 2}$ uniquely
   maximized on $[0, 1]$ at $x_h = \sqrt{(e^{2 h / 3} - 1) / (e^{2 h} - 1)}$, one-sided theoretical
   envelope and second-order bound, asymptotic expansion
   $\mu_h(\{1\}) / h = \mu(\{1\}) (1 - h^2 / 18) + O(h^3)$, and exactness of the normalized
   explicit Euler increment maximum.
2. **May's grazing resilience and saddle-node tipping model**
   ($\dot{x} = r x (1 - x / K) - x^2 / (1 + x^2)$ on $[0, \infty)$): $C^1$ forward-complete
   extension `grazingNonnegField`, general bistable attractor $\{x_+\}$ with basin $(x_u, \infty)$,
   continuous intensity formula and $O(h^2)$ sampled convergence, concrete verification at
   $(K = 10, r = 1 / 2, x_u = 2, x_+ = 4 + \sqrt{11})$, quantitative coalescence bound
   $\mu(\{x_+\}) \le (r + 1) (x_+ - x_u)$, and exact saddle-node bifurcation limit
   $\mu(\{x_+(r)\}) \to 0$ as $r \to r_*^+$ for $K = 10$.

## Main declarations

* `Papers.«arxiv-2608.02933».cubicBenchmarkField`, `cubicBenchmarkFlow`,
  `isForwardComplete_cubicBenchmarkField`, `forwardFlow_cubicBenchmarkField_eq`
* `Papers.«arxiv-2608.02933».isAttractor_cubicBenchmarkField`, `basin_cubicBenchmarkField`,
  `continuousIntensity_cubicBenchmarkField`, `sampledIntensity_cubicBenchmarkField`,
  `sampledIntensity_cubicBenchmarkField_eq_rpow`, `cubicBenchmarkField_sampled_div_bounds`,
  `cubicBenchmarkField_second_order_bound`, `isBigO_sampledIntensity_cubicBenchmarkField_sub`,
  `eulerCubicMap`, `sSup_eulerCubicMap_sub_div_Ioo`, `abs_eulerCubicMap_discrepancy`
* `Papers.«arxiv-2608.02933».grazingField`, `grazingNonnegField`,
  `contDiff_one_grazingNonnegField`, `isForwardComplete_grazingNonnegField`,
  `isAttractor_grazingNonnegField`, `basin_grazingNonnegField`,
  `continuousIntensity_grazingNonnegField`, `isBigO_sampledIntensity_grazingNonnegField`,
  `continuousIntensity_grazingNonnegField_le_mul_sub`,
  `continuousIntensity_grazingNonnegField_half_ten_pos`, `grazingSaddleNodeParam`,
  `grazingUpperEq`, `tendsto_continuousIntensity_grazing_saddleNode`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933v1`):
  `\label{subsec:exact-scalar-benchmark}`, `\label{eq:scalar-benchmark}`,
  `\label{eq:scalar-exact-discrete-intensity}`, `\label{eq:scalar-theoretical-bounds}`,
  `\label{eq:scalar-second-order-expansion}`, `\label{subsec:grazing}`, `\label{eq:grazing}`.

## Formalization notes

None.
-/

public section
noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Shared One-Dimensional Bistable Attractor Criterion -/

private lemma tendsto_forwardFlow_singleton_of_gt {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_neg : ∀ x > a, f x < 0) {x : ℝ} (hx : b < x) :
    Tendsto (fun t ↦ forwardFlow f t x) atTop (𝓝 a) := by
  have hdiff_eq : ∀ T₀ T₁ : ℝ, 0 ≤ T₀ → T₀ ≤ T₁ →
      forwardFlow f T₁ x - forwardFlow f T₀ x = ∫ s in T₀..T₁, f (forwardFlow f s x) := by
    intro T₀ T₁ hT₀_nn hT₀₁
    have hcont : ContinuousOn (fun s ↦ f (forwardFlow f s x)) (Ici 0) :=
      hlip.continuous.comp_continuousOn (continuousOn_forwardFlow_time hf x)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT₀_nn)
      ((hcont.mono (Icc_subset_Ici_iff hT₀₁ |>.mpr hT₀_nn)).intervalIntegrable_of_Icc hT₀₁)
    rw [forwardFlow_eq_add_intervalIntegral hlip hf (hT₀_nn.trans hT₀₁) x,
      forwardFlow_eq_add_intervalIntegral hlip hf hT₀_nn x]
    linarith [hadd]
  rcases lt_trichotomy x a with hxa | rfl | hax
  · have hx_cc : x ∈ Icc b a := ⟨hx.le, hxa.le⟩
    have hmono : Monotone (fun t ↦ forwardFlow f t x) := fun s t hst ↦ by
      rcases le_or_gt t 0 with ht0 | ht_pos
      · exact (le_of_eq (forwardFlow_of_nonpos f (hst.trans ht0) x)).trans_eq
          (forwardFlow_of_nonpos f ht0 x).symm
      · rcases le_or_gt s 0 with hs0 | hs_pos
        · dsimp only; rw [forwardFlow_of_nonpos f hs0 x]
          exact le_forwardFlow_of_mem_Icc hlip hf hfb hfa hf_pos ht_pos.le hx_cc
        · rw [show (fun t ↦ forwardFlow f t x) t = forwardFlow f (t - s + s) x by ring_nf,
            forwardFlow_add hlip hf (sub_nonneg.mpr hst) hs_pos.le x]
          exact le_forwardFlow_of_mem_Icc hlip hf hfb hfa hf_pos (sub_nonneg.mpr hst)
            (mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hfb hfa hs_pos.le hx_cc)
    have hle_a : ∀ t : ℝ, forwardFlow f t x ≤ a := fun t ↦ by
      rcases le_or_gt t 0 with ht0 | ht_pos
      · rw [forwardFlow_of_nonpos f ht0]; exact hxa.le
      · exact (mapsTo_forwardFlow_Icc_of_eq_zero hlip hf hfb hfa ht_pos.le hx_cc).2
    have hbdd : BddAbove (range fun t ↦ forwardFlow f t x) := ⟨a, forall_mem_range.mpr hle_a⟩
    set L : ℝ := ⨆ t : ℝ, forwardFlow f t x
    have hlim : Tendsto (fun t ↦ forwardFlow f t x) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
    have hLx : x ≤ L := by simpa only [forwardFlow_zero] using le_ciSup hbdd (0 : ℝ)
    suffices L = a by rwa [this] at hlim
    refine (ciSup_le hle_a).eq_of_not_lt fun hL_lt ↦ ?_
    have hfL : 0 < f L := hf_pos L ⟨hx.trans_le hLx, hL_lt⟩
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((hlip.continuous.tendsto L |>.comp hlim).eventually (Ioi_mem_nhds (half_lt_self hfL)))
    let T₀ : ℝ := max T 0
    let T₁ : ℝ := T₀ + 2 * (a - x) / f L + 1
    have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
    have hT₀₁ : T₀ ≤ T₁ := by
      dsimp [T₁]; linarith [div_nonneg (by linarith : 0 ≤ 2 * (a - x)) hfL.le]
    have hint : (T₁ - T₀) * (f L / 2) ≤ ∫ s in T₀..T₁, f (forwardFlow f s x) := by
      calc (T₁ - T₀) * (f L / 2)
        _ = ∫ _ in T₀..T₁, (f L / 2) := by simp [smul_eq_mul]; ring
        _ ≤ ∫ s in T₀..T₁, f (forwardFlow f s x) :=
            intervalIntegral.integral_mono_on hT₀₁ intervalIntegrable_const
              (((hlip.continuous.comp_continuousOn (continuousOn_forwardFlow_time hf x)).mono
                (Icc_subset_Ici_iff hT₀₁ |>.mpr hT₀_nn)).intervalIntegrable_of_Icc hT₀₁)
              fun s hs ↦ (hT s ((le_max_left T 0).trans hs.1)).le
    have hcalc : (T₁ - T₀) * (f L / 2) = a - x + f L / 2 := by
      dsimp [T₁]; field_simp [hfL.ne']; ring
    linarith [hdiff_eq T₀ T₁ hT₀_nn hT₀₁,
      le_forwardFlow_of_mem_Icc hlip hf hfb hfa hf_pos hT₀_nn hx_cc, hle_a T₁]
  · exact tendsto_const_nhds.congr fun t ↦ (forwardFlow_eq_self_of_apply_eq_zero hlip hfa t).symm
  · have hf_nonpos : ∀ z ≥ a, f z ≤ 0 := fun z hz ↦
      hz.eq_or_lt.elim (fun h ↦ by rw [← h, hfa]) (fun hgt ↦ (hf_neg z hgt).le)
    have hge_a : ∀ t : ℝ, a ≤ forwardFlow f t x := fun t ↦ by
      rcases le_or_gt t 0 with ht0 | ht_pos
      · rw [forwardFlow_of_nonpos f ht0]; exact hax.le
      · simpa only [forwardFlow_eq_self_of_apply_eq_zero hlip hfa t] using
          monotone_forwardFlow hlip hf ht_pos.le hax.le
    have hanti : Antitone (fun t ↦ forwardFlow f t x) := fun s t hst ↦ by
      rcases le_or_gt t 0 with ht0 | ht_pos
      · exact (le_of_eq (forwardFlow_of_nonpos f ht0 x)).trans_eq
          (forwardFlow_of_nonpos f (hst.trans ht0) x).symm
      · rcases le_or_gt s 0 with hs0 | hs_pos
        · dsimp only; rw [forwardFlow_of_nonpos f hs0 x]
          exact forwardFlow_le_of_ge hlip hf hfa hf_nonpos ht_pos.le hax.le
        · rw [show (fun t ↦ forwardFlow f t x) t = forwardFlow f (t - s + s) x by ring_nf,
            forwardFlow_add hlip hf (sub_nonneg.mpr hst) hs_pos.le x]
          exact forwardFlow_le_of_ge hlip hf hfa hf_nonpos (sub_nonneg.mpr hst) (hge_a s)
    have hbdd : BddBelow (range fun t ↦ forwardFlow f t x) := ⟨a, forall_mem_range.mpr hge_a⟩
    set L : ℝ := ⨅ t : ℝ, forwardFlow f t x
    have hlim : Tendsto (fun t ↦ forwardFlow f t x) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
    suffices L = a by rwa [this] at hlim
    refine ((le_ciInf hge_a).eq_of_not_lt fun hL_gt ↦ ?_).symm
    have hfL : f L < 0 := hf_neg L hL_gt
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((hlip.continuous.tendsto L |>.comp hlim).eventually
        (Iio_mem_nhds (by linarith : f L < f L / 2)))
    let T₀ : ℝ := max T 0
    let T₁ : ℝ := T₀ + 2 * (x - a) / (-f L) + 1
    have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
    have hT₀₁ : T₀ ≤ T₁ := by
      dsimp [T₁]; linarith [div_nonneg (by linarith : 0 ≤ 2 * (x - a)) (neg_nonneg.mpr hfL.le)]
    have hint : ∫ s in T₀..T₁, f (forwardFlow f s x) ≤ (T₁ - T₀) * (f L / 2) := by
      calc ∫ s in T₀..T₁, f (forwardFlow f s x)
        _ ≤ ∫ _ in T₀..T₁, (f L / 2) :=
            intervalIntegral.integral_mono_on hT₀₁
              (((hlip.continuous.comp_continuousOn (continuousOn_forwardFlow_time hf x)).mono
                (Icc_subset_Ici_iff hT₀₁ |>.mpr hT₀_nn)).intervalIntegrable_of_Icc hT₀₁)
              intervalIntegrable_const fun s hs ↦ (hT s ((le_max_left T 0).trans hs.1)).le
        _ = (T₁ - T₀) * (f L / 2) := by simp [smul_eq_mul]; ring
    have hcalc : (T₁ - T₀) * (f L / 2) = -(x - a) + f L / 2 := by
      dsimp [T₁]
      calc (T₀ + 2 * (x - a) / -f L + 1 - T₀) * (f L / 2)
        _ = -(x - a) * (f L / f L) + f L / 2 := by ring
        _ = -(x - a) + f L / 2 := by rw [div_self hfL.ne]; ring
    linarith [hdiff_eq T₀ T₁ hT₀_nn hT₀₁,
      forwardFlow_le_of_ge hlip hf hfa hf_nonpos hT₀_nn hax.le, hge_a T₁]

private lemma scalar_isAttractor_and_basin_Ioi {f : ℝ → ℝ} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {b a : ℝ} (hba : b < a) (hfb : f b = 0) (hfa : f a = 0)
    (hf_pos : ∀ x ∈ Ioo b a, 0 < f x) (hf_neg : ∀ x > a, f x < 0) :
    IsAttractor f {a} ∧ basin f {a} = Ioi b := by
  have hattr_Ioi : ∀ x ∈ Ioi b, Tendsto (fun t ↦ infDist (forwardFlow f t x) {a}) atTop (𝓝 0) :=
    fun x hx ↦ by
      simp_rw [infDist_singleton]
      simpa using (tendsto_forwardFlow_singleton_of_gt hlip hf hfb hfa hf_pos hf_neg hx).dist
        (tendsto_const_nhds (x := a))
  refine ⟨⟨singleton_nonempty a, isCompact_singleton, fun t _ ↦ ?_,
      Ioi b, isOpen_Ioi, singleton_subset_iff.mpr hba, hattr_Ioi⟩, ?_⟩
  · rw [image_singleton, forwardFlow_eq_self_of_apply_eq_zero hlip hfa t]
  · ext x; rw [mem_basin_iff, mem_Ioi]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hattr_Ioi x hx⟩
    by_contra! hx_le
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds (sub_pos.mpr hba)))
    have hle_b : forwardFlow f (max T 0) x ≤ b := by
      simpa only [forwardFlow_eq_self_of_apply_eq_zero hlip hfb (max T 0)] using
        monotone_forwardFlow hlip hf (le_max_right T 0) hx_le
    have hdist_ge : a - b ≤ infDist (forwardFlow f (max T 0) x) {a} := by
      rw [infDist_singleton, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    linarith [hT (max T 0) (le_max_left T 0)]

/-! ## 2. Smooth Scalar Cubic Benchmark ($\dot{x} = x - x^3$) -/

section CubicBenchmark

/-- Smooth bistable scalar benchmark vector field `f(x) = x - x ^ 3`. -/
def cubicBenchmarkField (x : ℝ) : ℝ := x - x ^ 3

/-- Function-level defining equality for `cubicBenchmarkField`. -/
theorem cubicBenchmarkField_def : cubicBenchmarkField = fun x ↦ x - x ^ 3 := by rfl

/-- Pointwise evaluation of `cubicBenchmarkField`. -/
@[simp, grind =]
theorem cubicBenchmarkField_apply (x : ℝ) : cubicBenchmarkField x = x - x ^ 3 := by rfl

/-- `cubicBenchmarkField` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_cubicBenchmarkField : ContDiff ℝ (⊤ : ℕ∞) cubicBenchmarkField := by
  rw [cubicBenchmarkField_def]; exact contDiff_id.sub (contDiff_id.pow 3)

/-- `cubicBenchmarkField` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_cubicBenchmarkField : LocallyLipschitz cubicBenchmarkField :=
  (contDiff_cubicBenchmarkField.of_le (by simp)).locallyLipschitz

/-- Exact equilibrium set `{-1, 0, 1}` of `cubicBenchmarkField`. -/
theorem cubicBenchmarkField_eq_zero_iff {x : ℝ} :
    cubicBenchmarkField x = 0 ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  rw [cubicBenchmarkField_apply, show x - x ^ 3 = -x * (x + 1) * (x - 1) by ring]
  simp only [mul_eq_zero, neg_eq_zero]
  constructor
  · rintro ((rfl | h) | h) <;>
      [exact Or.inr (Or.inl rfl); exact Or.inl (by linarith); exact Or.inr (Or.inr (by linarith))]
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Strict positivity of `cubicBenchmarkField` on `(0, 1)`. -/
theorem cubicBenchmarkField_pos_on_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < cubicBenchmarkField x :=
  fun x hx ↦ by
    rw [cubicBenchmarkField_apply, show x - x ^ 3 = x * (1 - x) * (1 + x) by ring]
    exact mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (by linarith [hx.1])

/-- Strict negativity of `cubicBenchmarkField` on `(1, ∞)`. -/
theorem cubicBenchmarkField_neg_of_gt_one : ∀ x > (1 : ℝ), cubicBenchmarkField x < 0 :=
  fun x hx ↦ by
    rw [cubicBenchmarkField_apply, show x - x ^ 3 = -x * (x - 1) * (x + 1) by ring]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx)) (by linarith)

/-- Nonpositivity of `cubicBenchmarkField` on `[1, ∞)`. -/
theorem cubicBenchmarkField_nonpos_of_ge_one : ∀ x ≥ (1 : ℝ), cubicBenchmarkField x ≤ 0 :=
  fun x hx ↦ hx.eq_or_lt.elim (fun h ↦ by simp [← h]) (fun hgt ↦
    (cubicBenchmarkField_neg_of_gt_one x hgt).le)

/-- Coercive decay of `cubicBenchmarkField` to `-∞` on `[1, ∞)`. -/
theorem exists_gt_one_cubicBenchmarkField_le_neg :
    ∀ r ≥ (0 : ℝ), ∃ xPlus > (1 : ℝ), ∀ x ≥ xPlus, cubicBenchmarkField x ≤ -r := fun r hr ↦
  ⟨r + 2, by linarith, fun x hx ↦ by
    rw [cubicBenchmarkField_apply]
    have h1 : x ^ 2 ≥ 4 := by nlinarith
    have h2 : x * (x ^ 2 - 1) ≥ x := by nlinarith
    linarith⟩

/-- Explicit forward flow map `x * e ^ t / √(1 + x ^ 2 * (e ^ (2 * t) - 1))` of
`cubicBenchmarkField` for `t ≥ 0` and all `x : ℝ`. -/
def cubicBenchmarkFlow (t x : ℝ) : ℝ :=
  x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1))

/-- Function-level defining equality for `cubicBenchmarkFlow`. -/
theorem cubicBenchmarkFlow_def :
    cubicBenchmarkFlow = fun t x ↦
      x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) := by rfl

/-- Pointwise evaluation of `cubicBenchmarkFlow`. -/
@[simp, grind =]
theorem cubicBenchmarkFlow_apply (t x : ℝ) :
    cubicBenchmarkFlow t x = x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) := by
  rfl

private lemma isGlobalForwardODESol_cubicBenchmarkFlow (x : ℝ) :
    ODE.IsGlobalForwardODESol cubicBenchmarkField univ x (fun t ↦ cubicBenchmarkFlow t x) := by
  refine ⟨by simp, fun _ _ ↦ trivial, fun t (_ : 0 ≤ t) ↦ ?_⟩
  let D : ℝ → ℝ := fun s ↦ 1 + x ^ 2 * (Real.exp (2 * s) - 1)
  have hD_ge : 1 ≤ D t := by
    have hexp : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by positivity)
    dsimp [D]; nlinarith [sq_nonneg x]
  have hD_pos : 0 < D t := zero_lt_one.trans_le hD_ge
  have hS_pos : 0 < Real.sqrt (D t) := Real.sqrt_pos.mpr hD_pos
  have hd_2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hd_D : HasDerivAt D (2 * x ^ 2 * Real.exp (2 * t)) t :=
    (((hd_2t.exp.sub_const 1).const_mul (x ^ 2)).const_add 1).congr_deriv (by ring)
  have hd_S : HasDerivAt (fun s ↦ Real.sqrt (D s))
      (x ^ 2 * Real.exp (2 * t) / Real.sqrt (D t)) t := by
    refine ((Real.hasDerivAt_sqrt hD_pos.ne').comp t hd_D).congr_deriv ?_
    field_simp [hS_pos.ne']
  have hd_num : HasDerivAt (fun s ↦ x * Real.exp s) (x * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul x
  refine ((hd_num.div hd_S hS_pos.ne').congr_deriv ?_).hasDerivWithinAt
  have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
  simp only [cubicBenchmarkField_apply, cubicBenchmarkFlow_apply, D, hexp2]
  field_simp [hS_pos.ne']

/-- `cubicBenchmarkField` is forward complete on `ℝ`. -/
theorem isForwardComplete_cubicBenchmarkField : IsForwardComplete cubicBenchmarkField :=
  fun x ↦ ⟨fun t ↦ cubicBenchmarkFlow t x, isGlobalForwardODESol_cubicBenchmarkFlow x⟩

/-- Agreement of `forwardFlow cubicBenchmarkField` with `cubicBenchmarkFlow` for `t ≥ 0`. -/
theorem forwardFlow_cubicBenchmarkField_eq_cubicBenchmarkFlow {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    forwardFlow cubicBenchmarkField t x = cubicBenchmarkFlow t x :=
  (eq_forwardFlow_of_isGlobalForwardODESol locallyLipschitz_cubicBenchmarkField
    (isGlobalForwardODESol_cubicBenchmarkFlow x) ht).symm

/-- Explicit global closed-form formula for `forwardFlow cubicBenchmarkField t x` (`t ≥ 0`). -/
theorem forwardFlow_cubicBenchmarkField_eq {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    forwardFlow cubicBenchmarkField t x =
      x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) :=
  forwardFlow_cubicBenchmarkField_eq_cubicBenchmarkFlow ht x

/-- `{1}` is a continuous-time attractor of `cubicBenchmarkField`. -/
theorem isAttractor_cubicBenchmarkField : IsAttractor cubicBenchmarkField {1} :=
  (scalar_isAttractor_and_basin_Ioi locallyLipschitz_cubicBenchmarkField
    isForwardComplete_cubicBenchmarkField zero_lt_one (by simp) (by simp)
    cubicBenchmarkField_pos_on_Ioo cubicBenchmarkField_neg_of_gt_one).1

/-- The basin of attraction of `{1}` under `cubicBenchmarkField` is `(0, ∞)`. -/
theorem basin_cubicBenchmarkField : basin cubicBenchmarkField {1} = Ioi 0 :=
  (scalar_isAttractor_and_basin_Ioi locallyLipschitz_cubicBenchmarkField
    isForwardComplete_cubicBenchmarkField zero_lt_one (by simp) (by simp)
    cubicBenchmarkField_pos_on_Ioo cubicBenchmarkField_neg_of_gt_one).2

private lemma cubicBenchmarkField_gap_factor (x : ℝ) :
    2 / (3 * Real.sqrt 3) - cubicBenchmarkField x =
      (x - 1 / Real.sqrt 3) ^ 2 * (x + 2 / Real.sqrt 3) := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hfac : (Real.sqrt 3 * x - 1) ^ 2 * (Real.sqrt 3 * x + 2) =
      2 - 3 * Real.sqrt 3 * (x - x ^ 3) := by
    linear_combination (Real.sqrt 3 * x ^ 3) * hs_sq
  have hsub : x - 1 / Real.sqrt 3 = (Real.sqrt 3 * x - 1) / Real.sqrt 3 := by
    field_simp [hs_pos.ne']
  have hadd : x + 2 / Real.sqrt 3 = (Real.sqrt 3 * x + 2) / Real.sqrt 3 := by
    field_simp [hs_pos.ne']
  rw [cubicBenchmarkField_apply, hsub, hadd, div_pow, div_mul_div_comm, hfac, hs_sq]
  field_simp [hs_pos.ne']

/-- Pointwise bound and unique maximizer `1 / √3` of `cubicBenchmarkField` on `[0, ∞)` (hence on
`[0, 1]`). -/
theorem cubicBenchmarkField_le_and_eq_iff_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    cubicBenchmarkField x ≤ 2 / (3 * Real.sqrt 3) ∧
      (cubicBenchmarkField x = 2 / (3 * Real.sqrt 3) ↔ x = 1 / Real.sqrt 3) := by
  have hpos : 0 < x + 2 / Real.sqrt 3 := add_pos_of_nonneg_of_pos hx (by positivity)
  have hgap := cubicBenchmarkField_gap_factor x
  refine ⟨by nlinarith [sq_nonneg (x - 1 / Real.sqrt 3)], ⟨fun heq ↦ ?_, fun hxeq ↦ ?_⟩⟩
  · have hmul0 : (x - 1 / Real.sqrt 3) ^ 2 * (x + 2 / Real.sqrt 3) = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_right hpos.ne'))
  · subst hxeq; linarith [cubicBenchmarkField_gap_factor (1 / Real.sqrt 3)]

/-- Exact continuous intensity `continuousIntensity cubicBenchmarkField {1} = 2 / (3 * √3)`. -/
theorem continuousIntensity_cubicBenchmarkField :
    continuousIntensity cubicBenchmarkField {1} = 2 / (3 * Real.sqrt 3) := by
  rw [continuousIntensity_singleton_eq_sSup locallyLipschitz_cubicBenchmarkField zero_lt_one
    (by simp) (by simp) cubicBenchmarkField_pos_on_Ioo basin_cubicBenchmarkField
    exists_gt_one_cubicBenchmarkField_le_neg]
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact (cubicBenchmarkField_le_and_eq_iff_of_nonneg hx.1).1
  · have hx_mem : 1 / Real.sqrt 3 ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr ?_⟩
      simp
    have hval := (cubicBenchmarkField_le_and_eq_iff_of_nonneg hx_mem.1).2.mpr rfl
    exact hval ▸ le_csSup (isCompact_Icc.image
      locallyLipschitz_cubicBenchmarkField.continuous).bddAbove ⟨1 / Real.sqrt 3, hx_mem, rfl⟩

/-- `cubicBenchmarkField` is `2`-Lipschitz on `[0, 1]`, whereas at the right critical fold
`2 / √3 > 1` one has `cubicBenchmarkField (2 / √3) = -continuousIntensity cubicBenchmarkField {1}`
and `|deriv cubicBenchmarkField (2 / √3)| = 3`. -/
theorem lipschitzOnWith_two_and_deriv_fold_cubicBenchmarkField :
    LipschitzOnWith 2 cubicBenchmarkField (Icc 0 1) ∧
      cubicBenchmarkField (2 / Real.sqrt 3) = -continuousIntensity cubicBenchmarkField {1} ∧
      |deriv cubicBenchmarkField (2 / √3)| = 3 := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_, ?_, ?_⟩
  · simp only [NNReal.coe_ofNat, Real.dist_eq, cubicBenchmarkField_apply]
    rw [show x - x ^ 3 - (y - y ^ 3) = (x - y) * (1 - (x ^ 2 + x * y + y ^ 2)) by ring, abs_mul]
    have hbd : |1 - (x ^ 2 + x * y + y ^ 2)| ≤ 2 :=
      abs_le.mpr ⟨by nlinarith [hx.1, hx.2, hy.1, hy.2], by nlinarith [hx.1, hx.2, hy.1, hy.2]⟩
    nlinarith [abs_nonneg (x - y)]
  · rw [continuousIntensity_cubicBenchmarkField, cubicBenchmarkField_apply]
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  · have hd : HasDerivAt cubicBenchmarkField (1 - 3 * (2 / Real.sqrt 3) ^ 2)
        (2 / Real.sqrt 3) := by
      rw [cubicBenchmarkField_def]
      exact (hasDerivAt_id' (2 / Real.sqrt 3)).sub (hasDerivAt_pow 3 (2 / Real.sqrt 3))
    rw [hd.deriv, div_pow, hs_sq]
    norm_num

private lemma cubicBenchmark_step_gap {h : ℝ} (hh : 0 < h) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    forwardFlow cubicBenchmarkField h x - x ≤
        Real.sqrt (Real.exp (2 * h / 3) - 1) ^ 3 / Real.sqrt (Real.exp (2 * h) - 1) ∧
      (forwardFlow cubicBenchmarkField h x - x =
          Real.sqrt (Real.exp (2 * h / 3) - 1) ^ 3 / Real.sqrt (Real.exp (2 * h) - 1) ↔
        x = Real.sqrt ((Real.exp (2 * h / 3) - 1) / (Real.exp (2 * h) - 1))) := by
  let q : ℝ := Real.exp (h / 3)
  have hq_gt : 1 < q := Real.one_lt_exp_iff.mpr (by positivity)
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  have hexp_h : Real.exp h = q ^ 3 := by dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_2h3 : Real.exp (2 * h / 3) = q ^ 2 := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_2h : Real.exp (2 * h) = q ^ 6 := by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hq2_sub : 0 < q ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hq_gt two_ne_zero)
  have hq6_sub : 0 < q ^ 6 - 1 := sub_pos.mpr (one_lt_pow₀ hq_gt (by norm_num))
  let D : ℝ := 1 + x ^ 2 * (q ^ 6 - 1)
  have hD_ge : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg x]
  have hD_le : D ≤ (q ^ 3) ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp [D]; nlinarith
  let u : ℝ := Real.sqrt D
  have hu_ge : 1 ≤ u := by simpa [u] using Real.sqrt_le_sqrt hD_ge
  have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge
  have hu_le : u ≤ q ^ 3 := (Real.sqrt_le_sqrt hD_le).trans_eq (Real.sqrt_sq (by positivity))
  have hu_sq : u ^ 2 = D := Real.sq_sqrt (zero_le_one.trans hD_ge)
  rw [forwardFlow_cubicBenchmarkField_eq hh.le x, hexp_h, hexp_2h3, hexp_2h]
  change x * q ^ 3 / u - x ≤ Real.sqrt (q ^ 2 - 1) ^ 3 / Real.sqrt (q ^ 6 - 1) ∧
    (x * q ^ 3 / u - x = Real.sqrt (q ^ 2 - 1) ^ 3 / Real.sqrt (q ^ 6 - 1) ↔
      x = Real.sqrt ((q ^ 2 - 1) / (q ^ 6 - 1)))
  rw [show x * q ^ 3 / u - x = x * (q ^ 3 - u) / u by field_simp [hu_pos.ne']]
  set A : ℝ := x * (q ^ 3 - u) / u
  set B : ℝ := Real.sqrt (q ^ 2 - 1) ^ 3 / Real.sqrt (q ^ 6 - 1)
  have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hu_le)) hu_pos.le
  have hB_pos : 0 < B := div_pos (pow_pos (Real.sqrt_pos.mpr hq2_sub) 3) (Real.sqrt_pos.mpr hq6_sub)
  have hsq_diff : B ^ 2 - A ^ 2 =
      (u - q) ^ 2 * ((u + q) * (q ^ 3 - u) + q * u * (q ^ 2 - 1)) / (u ^ 2 * (q ^ 6 - 1)) := by
    have hs2 : Real.sqrt (q ^ 2 - 1) ^ 2 = q ^ 2 - 1 := Real.sq_sqrt hq2_sub.le
    have hs6 : Real.sqrt (q ^ 6 - 1) ^ 2 = q ^ 6 - 1 := Real.sq_sqrt hq6_sub.le
    have hnum_s : (Real.sqrt (q ^ 2 - 1) ^ 3) ^ 2 = (q ^ 2 - 1) ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, hs2]
    dsimp [A, B]; rw [div_pow, div_pow, hnum_s, hs6]
    have hx2_eq : x ^ 2 * (q ^ 6 - 1) = u ^ 2 - 1 := by linarith [hu_sq]
    field_simp [hq6_sub.ne', hu_pos.ne']; linear_combination -(q ^ 3 - u) ^ 2 * hx2_eq
  have hfac_pos : 0 < (u + q) * (q ^ 3 - u) + q * u * (q ^ 2 - 1) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sub_nonneg.mpr hu_le))
      (mul_pos (mul_pos hq_pos hu_pos) hq2_sub)
  have hden_pos : 0 < u ^ 2 * (q ^ 6 - 1) := mul_pos (sq_pos_of_pos hu_pos) hq6_sub
  have hsq_le : A ^ 2 ≤ B ^ 2 := by
    linarith [div_nonneg (mul_nonneg (sq_nonneg (u - q)) hfac_pos.le) hden_pos.le]
  refine ⟨by nlinarith [hB_pos], ⟨fun heq ↦ ?_, fun hxeq ↦ ?_⟩⟩
  · have hdiv0 : (u - q) ^ 2 * ((u + q) * (q ^ 3 - u) + q * u * (q ^ 2 - 1)) /
        (u ^ 2 * (q ^ 6 - 1)) = 0 := by rw [← hsq_diff, heq, sub_self]
    have h0 := (div_eq_zero_iff.mp hdiv0).resolve_right hden_pos.ne'
    have huq : u = q := sub_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right hfac_pos.ne'))
    have hx_sq : x ^ 2 = (q ^ 2 - 1) / (q ^ 6 - 1) := by
      rw [eq_div_iff hq6_sub.ne']; linarith [hu_sq, show u ^ 2 = q ^ 2 by rw [huq]]
    rw [← hx_sq, Real.sqrt_sq hx.1]
  · have hx_sq : x ^ 2 = (q ^ 2 - 1) / (q ^ 6 - 1) := by
      rw [hxeq, Real.sq_sqrt (div_nonneg hq2_sub.le hq6_sub.le)]
    have hu2_eq : u ^ 2 = q ^ 2 := by
      calc u ^ 2 = 1 + x ^ 2 * (q ^ 6 - 1) := hu_sq
        _ = 1 + (q ^ 2 - 1) / (q ^ 6 - 1) * (q ^ 6 - 1) := by rw [hx_sq]
        _ = q ^ 2 := by field_simp [hq6_sub.ne']; ring
    have huq : u = q := by nlinarith [hu_pos, hq_pos]
    have hdiff0 : B ^ 2 - A ^ 2 = 0 := by rw [hsq_diff, huq]; simp
    nlinarith [hA_nn, hB_pos]

/-- For every `h > 0`, the exact step displacement `forwardFlow cubicBenchmarkField h x - x` on
`[0, 1]` is uniquely maximized at `xh = √((e ^ (2 * h / 3) - 1) / (e ^ (2 * h) - 1)) ∈ (0, 1)`
with maximum `√(e ^ (2 * h / 3) - 1) ^ 3 / √(e ^ (2 * h) - 1)`. -/
theorem cubicBenchmark_maximizer_mem_Ioo_and_sampledIntensity_sqrt {h : ℝ} (hh : 0 < h) :
    Real.sqrt ((Real.exp (2 * h / 3) - 1) / (Real.exp (2 * h) - 1)) ∈ Ioo (0 : ℝ) 1 ∧
      sampledIntensity cubicBenchmarkField h {1} =
        Real.sqrt (Real.exp (2 * h / 3) - 1) ^ 3 / Real.sqrt (Real.exp (2 * h) - 1) := by
  have hnum_pos : 0 < Real.exp (2 * h / 3) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hlt_exp : Real.exp (2 * h / 3) - 1 < Real.exp (2 * h) - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1
  have hden_pos : 0 < Real.exp (2 * h) - 1 := hnum_pos.trans hlt_exp
  let xh : ℝ := Real.sqrt ((Real.exp (2 * h / 3) - 1) / (Real.exp (2 * h) - 1))
  have hxh_oo : xh ∈ Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos), by
    simpa using Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hden_pos).mpr hlt_exp)⟩
  refine ⟨hxh_oo, ?_⟩
  rw [sampledIntensity_singleton_eq_sSup locallyLipschitz_cubicBenchmarkField
    isForwardComplete_cubicBenchmarkField zero_lt_one (by simp) (by simp)
    cubicBenchmarkField_pos_on_Ioo cubicBenchmarkField_nonpos_of_ge_one
    isAttractor_cubicBenchmarkField basin_cubicBenchmarkField
    exists_gt_one_cubicBenchmarkField_le_neg hh]
  obtain ⟨hgreat, _, _⟩ := isGreatest_forwardFlow_sub_Icc locallyLipschitz_cubicBenchmarkField
    isForwardComplete_cubicBenchmarkField zero_lt_one (by simp) (by simp)
    cubicBenchmarkField_pos_on_Ioo hh
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact (cubicBenchmark_step_gap hh hx).1
  · exact ((cubicBenchmark_step_gap hh (Ioo_subset_Icc_self hxh_oo)).2.mpr rfl) ▸
      hgreat.2 ⟨xh, Ioo_subset_Icc_self hxh_oo, rfl⟩

/-- Exact closed-form sampled intensity `(e ^ (2 * h / 3) - 1) ^ (3 / 2) / √(e ^ (2 * h) - 1)`
of `cubicBenchmarkField` for `h > 0`. -/
theorem sampledIntensity_cubicBenchmarkField {h : ℝ} (hh : 0 < h) :
    sampledIntensity cubicBenchmarkField h {1} =
      (Real.exp (2 * h / 3) - 1) ^ ((3 : ℝ) / 2) / Real.sqrt (Real.exp (2 * h) - 1) := by
  have hnn : 0 ≤ Real.exp (2 * h / 3) - 1 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).le
  rw [(cubicBenchmark_maximizer_mem_Ioo_and_sampledIntensity_sqrt hh).2,
    Real.pow_sqrt_eq_rpow hnn 3]
  norm_num

/-- Fractional-power representation
`(e ^ (2 * h / 3) - 1) ^ (3 / 2) / (e ^ (2 * h) - 1) ^ (1 / 2)` of the sampled intensity for
`h > 0`. -/
theorem sampledIntensity_cubicBenchmarkField_eq_rpow {h : ℝ} (hh : 0 < h) :
    sampledIntensity cubicBenchmarkField h {1} =
      (Real.exp (2 * h / 3) - 1) ^ ((3 : ℝ) / 2) / (Real.exp (2 * h) - 1) ^ ((1 : ℝ) / 2) := by
  rw [sampledIntensity_cubicBenchmarkField hh, Real.sqrt_eq_rpow]

/-- Exact one-sided theoretical sampling envelope for `cubicBenchmarkField` (`L = 2` on `[0, 1]`).
-/
theorem cubicBenchmarkField_sampled_div_bounds {h : ℝ} (hh : 0 < h) :
    (2 / (3 * Real.sqrt 3)) * ((1 - Real.exp (-2 * h)) / (2 * h)) ≤
        sampledIntensity cubicBenchmarkField h {1} / h ∧
      sampledIntensity cubicBenchmarkField h {1} / h ≤ 2 / (3 * Real.sqrt 3) := by
  obtain ⟨hlo, hhi⟩ := sampledIntensity_div_bounds locallyLipschitz_cubicBenchmarkField
    isForwardComplete_cubicBenchmarkField zero_lt_one (by simp) (by simp)
    cubicBenchmarkField_pos_on_Ioo cubicBenchmarkField_nonpos_of_ge_one
    isAttractor_cubicBenchmarkField basin_cubicBenchmarkField
    exists_gt_one_cubicBenchmarkField_le_neg
    lipschitzOnWith_two_and_deriv_fold_cubicBenchmarkField.1 hh
  rw [continuousIntensity_cubicBenchmarkField] at hlo hhi
  simp only [NNReal.coe_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte] at hlo
  exact ⟨by linarith, hhi⟩

/-- Quantitative second-order upper bound `0 ≤ 2 / (3 * √3) - μ_h({1}) / h ≤ (4 / 27) * h ^ 2`
for `cubicBenchmarkField` (`L₂ = max_{[0, 1]} |f''| = 6`). -/
theorem cubicBenchmarkField_second_order_bound {h : ℝ} (hh : 0 < h) :
    0 ≤ 2 / (3 * Real.sqrt 3) - sampledIntensity cubicBenchmarkField h {1} / h ∧
      2 / (3 * Real.sqrt 3) - sampledIntensity cubicBenchmarkField h {1} / h ≤
        (4 / 27) * h ^ 2 := by
  obtain ⟨h0, hle⟩ := scalar_second_order_convergence locallyLipschitz_cubicBenchmarkField
    isForwardComplete_cubicBenchmarkField zero_lt_one (by simp) (by simp)
    cubicBenchmarkField_pos_on_Ioo cubicBenchmarkField_nonpos_of_ge_one
    isAttractor_cubicBenchmarkField basin_cubicBenchmarkField
    exists_gt_one_cubicBenchmarkField_le_neg
    (contDiff_cubicBenchmarkField.contDiffOn.of_le (by norm_num)) hh
  rw [continuousIntensity_cubicBenchmarkField] at h0 hle
  refine ⟨h0, hle.trans ?_⟩
  have hL₂_le : sSup ((fun x ↦ |iteratedDerivWithin 2 cubicBenchmarkField (Icc 0 1) x|) ''
      Icc 0 1) ≤ 6 := by
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hit : iteratedDerivWithin 2 cubicBenchmarkField (Icc 0 1) x = -6 * x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((contDiff_cubicBenchmarkField.contDiffAt).of_le (by simp)) hx, iteratedDeriv_succ,
        iteratedDeriv_one]
      have hd1 : deriv cubicBenchmarkField = fun z ↦ 1 - 3 * z ^ 2 := funext fun z ↦ by
        rw [cubicBenchmarkField_def]
        exact (((hasDerivAt_id' z).sub (hasDerivAt_pow 3 z)).congr_deriv (by ring)).deriv
      rw [hd1]
      exact (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3)).congr_deriv
        (by ring)).deriv
    dsimp only
    rw [hit, abs_mul, abs_of_neg (by norm_num : (-6 : ℝ) < 0), abs_of_nonneg hx.1]
    linarith [hx.2]
  have hμ_sq : (2 / (3 * Real.sqrt 3)) ^ 2 = (4 : ℝ) / 27 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hμ_sq]; nlinarith [sq_nonneg h]

private lemma exp_small_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t + t ^ 3 / 6 ≤ (Real.exp t - Real.exp (-t)) / 2 ∧
      (Real.exp t - Real.exp (-t)) / 2 ≤ t + t ^ 3 / 6 + t ^ 5 / 30) ∧
    (1 + t ^ 2 / 2 ≤ (Real.exp t + Real.exp (-t)) / 2 ∧
      (Real.exp t + Real.exp (-t)) / 2 ≤ 1 + t ^ 2 / 2 + t ^ 4 / 6) := by
  have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith, ht1⟩
  have habs_neg : |-t| ≤ 1 := by simpa [abs_neg] using habs
  have h5p := Real.exp_bound habs (n := 5) (by norm_num)
  have h5m := Real.exp_bound habs_neg (n := 5) (by norm_num)
  have h4p := Real.exp_bound habs (n := 4) (by norm_num)
  have h4m := Real.exp_bound habs_neg (n := 4) (by norm_num)
  have h6p := Real.exp_bound habs (n := 6) (by norm_num)
  have h6m := Real.exp_bound habs_neg (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.succ_eq_add_one, pow_zero, pow_one, Nat.cast_ofNat,
    abs_of_nonneg ht0, abs_neg] at h5p h5m h4p h4m h6p h6m
  rw [abs_le] at h5p h5m h4p h4m h6p h6m
  have ht5 : t ^ 6 ≤ t ^ 5 := by nlinarith [pow_nonneg ht0 5]
  have ht4 : t ^ 5 ≤ t ^ 4 := by nlinarith [pow_nonneg ht0 4]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma cubic_asymptotic_inner_bound {u A w : ℝ} (hu0 : 0 < u) (hu4 : u ≤ 1 / 4)
    (hA_lo : 1 + u ^ 2 / 6 ≤ A) (hA_hi : A ≤ 1 + u ^ 2 / 6 + u ^ 4 / 30)
    (hw_lo : 4 / 3 * u ^ 2 ≤ w) (hw_hi : w ≤ 4 / 3 * u ^ 2 + 32 / 9 * u ^ 4) :
    |A * (1 / Real.sqrt (1 + w)) - (1 - u ^ 2 / 2)| ≤ (3 * u) ^ 3 := by
  have hw_nn : 0 ≤ w := (by positivity : (0 : ℝ) ≤ 4 / 3 * u ^ 2).trans hw_lo
  have hu2 : u ^ 2 ≤ 1 / 16 := by nlinarith
  have hw_le1 : w ≤ 1 := by
    have : 32 / 9 * u ^ 4 ≤ 32 / 9 * ((1 / 16) * (1 / 16)) := by nlinarith
    linarith
  have h1w_pos : 0 < Real.sqrt (1 + w) := Real.sqrt_pos.mpr (by linarith)
  have hinv_lo : 1 - w / 2 ≤ 1 / Real.sqrt (1 + w) := by
    rw [le_div_iff₀ h1w_pos]
    have h1 : (1 - w / 2) ^ 2 * (1 + w) = 1 - w ^ 2 * (3 - w) / 4 := by ring
    have h2 : 0 ≤ w ^ 2 * (3 - w) / 4 :=
      div_nonneg (mul_nonneg (sq_nonneg w) (by linarith)) (by norm_num)
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + w), sq_nonneg (1 - w / 2),
      mul_nonneg (by linarith : 0 ≤ 1 - w / 2) h1w_pos.le]
  have hinv_hi : 1 / Real.sqrt (1 + w) ≤ 1 - w / 2 + w ^ 2 := by
    rw [div_le_iff₀ h1w_pos]
    have h1 : (1 - w / 2 + w ^ 2) ^ 2 * (1 + w) =
        1 + w ^ 2 * (5 / 4 + 5 / 4 * w + w ^ 3) := by ring
    have h2 : 0 ≤ 5 / 4 + 5 / 4 * w + w ^ 3 := by positivity
    have h3 : 1 ≤ ((1 - w / 2 + w ^ 2) * Real.sqrt (1 + w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), h1]
      linarith [mul_nonneg (sq_nonneg w) h2]
    nlinarith [mul_nonneg (by nlinarith [sq_nonneg w] : 0 ≤ 1 - w / 2 + w ^ 2) h1w_pos.le]
  have hA_nn : 0 ≤ A := (by positivity : (0 : ℝ) ≤ 1 + u ^ 2 / 6).trans hA_lo
  have hu4_nn : 0 ≤ u ^ 4 := pow_nonneg hu0.le 4
  have hlo : 1 - u ^ 2 / 2 - 3 * u ^ 4 ≤ A * (1 / Real.sqrt (1 + w)) := by
    have h1 := mul_le_mul hA_lo hinv_lo (by linarith) hA_nn
    have h2 : 1 - 2 / 3 * u ^ 2 - 16 / 9 * u ^ 4 ≤ 1 - w / 2 := by linarith
    have h3 : (1 + u ^ 2 / 6) * (1 - 2 / 3 * u ^ 2 - 16 / 9 * u ^ 4) ≤
        (1 + u ^ 2 / 6) * (1 - w / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (1 + u ^ 2 / 6) * (1 - 2 / 3 * u ^ 2 - 16 / 9 * u ^ 4) -
        (1 - u ^ 2 / 2 - 3 * u ^ 4) = u ^ 4 * (10 / 9 - 8 / 27 * u ^ 2) := by ring
    have h5 : 0 ≤ u ^ 4 * (10 / 9 - 8 / 27 * u ^ 2) := mul_nonneg hu4_nn (by linarith)
    linarith
  have hhi : A * (1 / Real.sqrt (1 + w)) ≤ 1 - u ^ 2 / 2 + 6 * u ^ 4 := by
    have hw_le_2u2 : w ≤ 2 * u ^ 2 := by
      have : 32 / 9 * u ^ 4 ≤ 32 / 9 * (1 / 16) * u ^ 2 := by nlinarith [sq_nonneg u]
      linarith
    have hw2 : w ^ 2 ≤ 4 * u ^ 4 := (pow_le_pow_left₀ hw_nn hw_le_2u2 2).trans_eq (by ring)
    have h1 := mul_le_mul hA_hi hinv_hi (by positivity) (by positivity)
    have h2 : 1 - w / 2 + w ^ 2 ≤ 1 - 2 / 3 * u ^ 2 + 4 * u ^ 4 := by linarith
    have h3 : (1 + u ^ 2 / 6 + u ^ 4 / 30) * (1 - w / 2 + w ^ 2) ≤
        (1 + u ^ 2 / 6 + u ^ 4 / 30) * (1 - 2 / 3 * u ^ 2 + 4 * u ^ 4) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (1 - u ^ 2 / 2 + 6 * u ^ 4) -
        (1 + u ^ 2 / 6 + u ^ 4 / 30) * (1 - 2 / 3 * u ^ 2 + 4 * u ^ 4) =
        u ^ 4 * (187 / 90 - 29 / 45 * u ^ 2 - 2 / 15 * u ^ 4) := by ring
    have hu4_le : u ^ 4 ≤ 1 / 256 := by nlinarith
    have h5 : 0 ≤ u ^ 4 * (187 / 90 - 29 / 45 * u ^ 2 - 2 / 15 * u ^ 4) :=
      mul_nonneg hu4_nn (by linarith)
    linarith
  have h6u4 : 6 * u ^ 4 ≤ (3 * u) ^ 3 := by
    have : 6 * u ^ 4 = (6 * u) * u ^ 3 := by ring
    have : 6 * u ≤ 27 := by linarith
    nlinarith [pow_nonneg hu0.le 3]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact second-order asymptotic expansion
`sampledIntensity cubicBenchmarkField h {1} / h = (2 / (3 * √3)) * (1 - h ^ 2 / 18) + O(h ^ 3)`
as `h → 0⁺`. -/
theorem isBigO_sampledIntensity_cubicBenchmarkField_sub :
    (fun h : ℝ ↦ sampledIntensity cubicBenchmarkField h {1} / h -
        (2 / (3 * Real.sqrt 3)) * (1 - h ^ 2 / 18)) =O[𝓝[>] 0] (fun h ↦ h ^ 3) := by
  refine IsBigO.of_bound 1 ?_
  have hnhds : Ioo (0 : ℝ) (3 / 4) ∈ 𝓝[>] 0 :=
    mem_nhdsWithin.mpr ⟨Iio (3 / 4), isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hnhds] with h ⟨hh0, hh_lt⟩
  let u : ℝ := h / 3
  have hu0 : 0 < u := by dsimp [u]; positivity
  obtain ⟨⟨hS_lo, hS_hi⟩, _⟩ := exp_small_bounds hu0.le (by dsimp [u]; linarith)
  obtain ⟨_, ⟨hC_lo, hC_hi⟩⟩ :=
    exp_small_bounds (by positivity : 0 ≤ 2 * u) (by dsimp [u]; linarith)
  set A : ℝ := (Real.exp u - Real.exp (-u)) / (2 * u)
  set C₂ : ℝ := (Real.exp (2 * u) + Real.exp (-(2 * u))) / 2
  set w : ℝ := 2 / 3 * (C₂ - 1)
  have hA_lo : 1 + u ^ 2 / 6 ≤ A := by
    rw [show A = ((Real.exp u - Real.exp (-u)) / 2) / u by dsimp [A]; ring, le_div_iff₀ hu0]
    linarith
  have hA_hi : A ≤ 1 + u ^ 2 / 6 + u ^ 4 / 30 := by
    rw [show A = ((Real.exp u - Real.exp (-u)) / 2) / u by dsimp [A]; ring, div_le_iff₀ hu0]
    linarith
  have hratio_eq : sampledIntensity cubicBenchmarkField h {1} / h =
      (2 / (3 * Real.sqrt 3)) * (A * (1 / Real.sqrt (1 + w))) := by
    rw [(cubicBenchmark_maximizer_mem_Ioo_and_sampledIntensity_sqrt hh0).2]
    let q : ℝ := Real.exp u
    have hq_gt : 1 < q := Real.one_lt_exp_iff.mpr hu0
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt
    have hexp_2h3 : Real.exp (2 * h / 3) = q ^ 2 := by
      dsimp [q, u]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_2h : Real.exp (2 * h) = q ^ 6 := by
      dsimp [q, u]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hq2_nn : 0 ≤ q ^ 2 - 1 := sub_nonneg.mpr (one_le_pow₀ hq_gt.le)
    have hq4_pos : 0 < q ^ 4 + q ^ 2 + 1 := by positivity
    have hsqrt6 : Real.sqrt (q ^ 6 - 1) =
        Real.sqrt (q ^ 2 - 1) * Real.sqrt (q ^ 4 + q ^ 2 + 1) := by
      rw [show q ^ 6 - 1 = (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1) by ring, Real.sqrt_mul hq2_nn]
    have hsqrt_pow3 : Real.sqrt (q ^ 2 - 1) ^ 3 = (q ^ 2 - 1) * Real.sqrt (q ^ 2 - 1) := by
      rw [pow_succ, Real.sq_sqrt hq2_nn]
    have hsqrt_ne : Real.sqrt (q ^ 2 - 1) ≠ 0 :=
      (Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_pow₀ hq_gt two_ne_zero))).ne'
    have hA_q : A = (q ^ 2 - 1) / (2 * u * q) := by
      dsimp [A, q]; rw [Real.exp_neg]; field_simp [hq_pos.ne', hu0.ne']
    have hw_q : 1 + w = (q ^ 4 + q ^ 2 + 1) / (3 * q ^ 2) := by
      have hexp2 : Real.exp (2 * u) = q ^ 2 := by rw [two_mul, Real.exp_add, sq]
      dsimp [w, C₂]; rw [Real.exp_neg, hexp2]; field_simp [hq_pos.ne']; ring
    have hsqrt_1w : Real.sqrt (1 + w) = Real.sqrt (q ^ 4 + q ^ 2 + 1) / (Real.sqrt 3 * q) := by
      rw [hw_q, Real.sqrt_div hq4_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
        Real.sqrt_sq hq_pos.le]
    rw [hexp_2h3, hexp_2h, hsqrt6, hsqrt_pow3, hA_q, hsqrt_1w, show h = 3 * u by dsimp [u]; ring]
    have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq4_ne : Real.sqrt (q ^ 4 + q ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hq4_pos).ne'
    field_simp [hsqrt_ne, hsq4_ne, hs3_ne, hq_pos.ne', hu0.ne']
  have hcoeff_lt : 2 / (3 * Real.sqrt 3) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ Real.sqrt 3 by simp]
  have hmain_eq : sampledIntensity cubicBenchmarkField h {1} / h -
      (2 / (3 * Real.sqrt 3)) * (1 - h ^ 2 / 18) =
      (2 / (3 * Real.sqrt 3)) * (A * (1 / Real.sqrt (1 + w)) - (1 - u ^ 2 / 2)) := by
    rw [hratio_eq, show u ^ 2 / 2 = h ^ 2 / 18 by dsimp [u]; ring]; ring
  rw [hmain_eq, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (pow_pos hh0 3),
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * Real.sqrt 3))]
  have hw_lo : 4 / 3 * u ^ 2 ≤ w := by
    have h1 : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
    dsimp only [w]; linarith [hC_lo]
  have hw_hi : w ≤ 4 / 3 * u ^ 2 + 32 / 9 * u ^ 4 := by
    have h1 : (2 * u) ^ 2 = 4 * u ^ 2 := by ring
    have h2 : (2 * u) ^ 4 = 16 * u ^ 4 := by ring
    dsimp only [w]; linarith [hC_hi]
  have hinner := cubic_asymptotic_inner_bound (w := w) hu0 (by dsimp [u]; linarith) hA_lo hA_hi
    hw_lo hw_hi
  rw [show (3 * u) ^ 3 = h ^ 3 by dsimp [u]; ring] at hinner
  exact (mul_le_of_le_one_left (abs_nonneg _) hcoeff_lt).trans hinner

/-- Explicit Euler discretization `Ψ_h^E(x) = x + h * (x - x ^ 3)` of `cubicBenchmarkField`. -/
def eulerCubicMap (h x : ℝ) : ℝ := x + h * cubicBenchmarkField x

/-- Function-level defining equality for `eulerCubicMap`. -/
theorem eulerCubicMap_def : eulerCubicMap = fun h x ↦ x + h * cubicBenchmarkField x := by rfl

/-- Pointwise evaluation of `eulerCubicMap`. -/
@[simp, grind =]
theorem eulerCubicMap_apply (h x : ℝ) : eulerCubicMap h x = x + h * cubicBenchmarkField x := by
  rfl

private lemma sSup_eulerCubicMap_sub_div_of_mem {S : Set ℝ} (hS : S ⊆ Ici 0)
    (hx_mem : 1 / Real.sqrt 3 ∈ S) {h : ℝ} (hh : 0 < h) :
    sSup ((fun x ↦ eulerCubicMap h x - x) '' S) / h =
      continuousIntensity cubicBenchmarkField {1} := by
  rw [continuousIntensity_cubicBenchmarkField, div_eq_iff hh.ne']
  have hub : ∀ y ∈ (fun x ↦ eulerCubicMap h x - x) '' S, y ≤ 2 / (3 * Real.sqrt 3) * h := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [eulerCubicMap_apply, add_sub_cancel_left]
    nlinarith [(cubicBenchmarkField_le_and_eq_iff_of_nonneg (hS hx)).1]
  refine le_antisymm (csSup_le (⟨_, 1 / Real.sqrt 3, hx_mem, rfl⟩) hub) ?_
  have hval : eulerCubicMap h (1 / Real.sqrt 3) - 1 / Real.sqrt 3 =
      2 / (3 * Real.sqrt 3) * h := by
    simp only [eulerCubicMap_apply, add_sub_cancel_left]
    rw [(cubicBenchmarkField_le_and_eq_iff_of_nonneg (hS hx_mem)).2.mpr rfl, mul_comm]
  exact hval ▸ le_csSup ⟨2 / (3 * Real.sqrt 3) * h, hub⟩ ⟨1 / Real.sqrt 3, hx_mem, rfl⟩

/-- Exactness of the normalized explicit Euler one-step increment supremum on `(0, 1)` for `h > 0`.
-/
theorem sSup_eulerCubicMap_sub_div_Ioo {h : ℝ} (hh : 0 < h) :
    sSup ((fun x ↦ eulerCubicMap h x - x) '' Ioo 0 1) / h =
      continuousIntensity cubicBenchmarkField {1} :=
  sSup_eulerCubicMap_sub_div_of_mem (S := Ioo 0 1) (fun _ hx ↦ hx.1.le)
    ⟨by positivity, (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      (Real.lt_sqrt (by norm_num) |>.mpr (by norm_num))⟩ hh

/-- Exactness of the normalized explicit Euler one-step increment supremum on `[0, 1]` for `h > 0`.
-/
theorem sSup_eulerCubicMap_sub_div_Icc {h : ℝ} (hh : 0 < h) :
    sSup ((fun x ↦ eulerCubicMap h x - x) '' Icc 0 1) / h =
      continuousIntensity cubicBenchmarkField {1} :=
  sSup_eulerCubicMap_sub_div_of_mem (S := Icc 0 1) Icc_subset_Ici_self
    ⟨by positivity, (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (by simp)⟩ hh

/-- The normalized explicit Euler increment error relative to the exact sampled map equals the
intrinsic continuous-to-sampled discrepancy `|μ_h({1}) / h - μ({1})|` for every `h > 0`. -/
theorem abs_eulerCubicMap_discrepancy {h : ℝ} (hh : 0 < h) :
    |sSup ((fun x ↦ eulerCubicMap h x - x) '' Ioo 0 1) / h -
        sampledIntensity cubicBenchmarkField h {1} / h| =
      |sampledIntensity cubicBenchmarkField h {1} / h -
        continuousIntensity cubicBenchmarkField {1}| := by
  rw [sSup_eulerCubicMap_sub_div_Ioo hh, abs_sub_comm]

end CubicBenchmark

/-! ## 3. May's Grazing Resilience and Saddle-Node Tipping Model -/

section MayGrazingModel

/-- May's grazing model vector field `f(x; r, K) = r * x * (1 - x / K) - x ^ 2 / (1 + x ^ 2)`. -/
def grazingField (r K x : ℝ) : ℝ := r * x * (1 - x / K) - x ^ 2 / (1 + x ^ 2)

/-- Function-level defining equality for `grazingField`. -/
theorem grazingField_def :
    grazingField = fun r K x ↦ r * x * (1 - x / K) - x ^ 2 / (1 + x ^ 2) := by rfl

/-- Pointwise evaluation of `grazingField`. -/
@[simp, grind =]
theorem grazingField_apply (r K x : ℝ) :
    grazingField r K x = r * x * (1 - x / K) - x ^ 2 / (1 + x ^ 2) := by rfl

/-- Smoothness (`C^∞`) of `grazingField r K` on `ℝ`. -/
theorem contDiff_grazingField (r K : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (grazingField r K) := by
  rw [grazingField_def]
  exact ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub (contDiff_id.div_const K))).sub
    ((contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ by positivity)

/-- Derivative formula for `grazingField r K` at every `x : ℝ`. -/
theorem hasDerivAt_grazingField (r K x : ℝ) :
    HasDerivAt (grazingField r K) (r * (1 - 2 * x / K) - 2 * x / (1 + x ^ 2) ^ 2) x := by
  rw [grazingField_def]
  have h1 : HasDerivAt (fun z : ℝ ↦ r * z * (1 - z / K)) (r * (1 - 2 * x / K)) x := by
    have ha : HasDerivAt (fun z : ℝ ↦ r * z) r x := by simpa using (hasDerivAt_id' x).const_mul r
    have hdiv : HasDerivAt (fun z : ℝ ↦ z / K) (1 / K) x := by
      simpa [one_div] using (hasDerivAt_id' x).div_const K
    have hb : HasDerivAt (fun z : ℝ ↦ 1 - z / K) (-(1 / K)) x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_sub hdiv).congr_deriv (by ring)
    exact (ha.mul hb).congr_deriv (by ring)
  have hden_pos : 0 < 1 + x ^ 2 := by positivity
  have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / (1 + z ^ 2)) (2 * x / (1 + x ^ 2) ^ 2) x :=
    ((hasDerivAt_pow 2 x).div
      ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)) hden_pos.ne').congr_deriv
      (by ring)
  exact h1.fun_sub h2

/-- Forward-complete `C^1` extension of `grazingField r K` matching `grazingField r K` identically
on the physical nonnegative state space `[0, ∞)` and equal to `r * x` on `(-∞, 0)`. -/
def grazingNonnegField (r K x : ℝ) : ℝ := if 0 ≤ x then grazingField r K x else r * x

/-- Function-level defining equality for `grazingNonnegField`. -/
theorem grazingNonnegField_def :
    grazingNonnegField = fun r K x ↦ if 0 ≤ x then grazingField r K x else r * x := by rfl

/-- On `[0, ∞)`, `grazingNonnegField r K` coincides with `grazingField r K`. -/
@[grind =]
theorem grazingNonnegField_of_nonneg (r K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    grazingNonnegField r K x = grazingField r K x := by
  rw [grazingNonnegField_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- On `(-∞, 0)`, `grazingNonnegField r K x = r * x`. -/
@[grind =]
theorem grazingNonnegField_of_neg (r K : ℝ) {x : ℝ} (hx : x < 0) :
    grazingNonnegField r K x = r * x := by
  rw [grazingNonnegField_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- On `(-∞, 0]`, `grazingNonnegField r K x = r * x`. -/
theorem grazingNonnegField_of_nonpos (r K : ℝ) {x : ℝ} (hx : x ≤ 0) :
    grazingNonnegField r K x = r * x :=
  hx.eq_or_lt.elim (fun h ↦ by rw [h, grazingNonnegField_def]; simp) (grazingNonnegField_of_neg r K)

/-- `grazingNonnegField r K` vanishes at the boundary equilibrium `0`. -/
@[simp, grind =]
theorem grazingNonnegField_zero (r K : ℝ) : grazingNonnegField r K 0 = 0 := by
  rw [grazingNonnegField_def]; simp

/-- Exact agreement `EqOn (grazingNonnegField r K) (grazingField r K) (Ici 0)`. -/
theorem eqOn_grazingNonnegField_Ici (r K : ℝ) :
    EqOn (grazingNonnegField r K) (grazingField r K) (Ici 0) :=
  fun _ hx ↦ grazingNonnegField_of_nonneg r K hx

private lemma hasDerivAt_grazingNonnegField (r K x : ℝ) :
    HasDerivAt (grazingNonnegField r K)
      (if 0 ≤ x then r * (1 - 2 * x / K) - 2 * x / (1 + x ^ 2) ^ 2 else r) x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · simp only [not_le.mpr hneg, ↓reduceIte]
    have hd : HasDerivAt (fun z : ℝ ↦ r * z) r x := by simpa using (hasDerivAt_id' x).const_mul r
    exact hd.congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hneg] with z hz using grazingNonnegField_of_neg r K hz
  · simp only [le_rfl, ↓reduceIte, mul_zero, zero_div, sub_zero, mul_one]
    rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
    have hbd : Tendsto (fun t : ℝ ↦ (|r / K| + 1) * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (|r / K| + 1) * |t|) (𝓝 0)
          (𝓝 ((|r / K| + 1) * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      rw [abs_zero, mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [zero_add, grazingNonnegField_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · rw [grazingNonnegField_of_neg r K ht_neg,
        show t⁻¹ * (r * t) - r = 0 by field_simp [ht]; ring, abs_zero]
      positivity
    · rw [grazingNonnegField_of_nonneg r K ht_pos.le, grazingField_apply,
        show t⁻¹ * (r * t * (1 - t / K) - t ^ 2 / (1 + t ^ 2)) - r =
          -(r / K + 1 / (1 + t ^ 2)) * t by field_simp [ht]; ring, abs_mul, abs_neg]
      have hdiv_le : |1 / (1 + t ^ 2)| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) (by positivity)
      exact mul_le_mul_of_nonneg_right ((abs_add_le (r / K) _).trans (by linarith)) (abs_nonneg t)
  · simp only [hpos.le, ↓reduceIte]
    exact (hasDerivAt_grazingField r K x).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hpos] with z (hz : 0 < z)
        using grazingNonnegField_of_nonneg r K hz.le

/-- `grazingNonnegField r K` is continuously differentiable (`C^1`) on all of `ℝ`. -/
theorem contDiff_one_grazingNonnegField (r K : ℝ) : ContDiff ℝ 1 (grazingNonnegField r K) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_grazingNonnegField r K x).differentiableAt, ?_⟩
  rw [show deriv (grazingNonnegField r K) =
      fun x ↦ if 0 ≤ x then r * (1 - 2 * x / K) - 2 * x / (1 + x ^ 2) ^ 2 else r from
    funext fun x ↦ (hasDerivAt_grazingNonnegField r K x).deriv]
  have hc1 : Continuous (fun x : ℝ ↦ r * (1 - 2 * x / K) - 2 * x / (1 + x ^ 2) ^ 2) :=
    (continuous_const.mul (continuous_const.sub ((continuous_const.mul continuous_id).div_const K)))
      |>.sub ((continuous_const.mul continuous_id).div
        ((continuous_const.add (continuous_id.pow 2)).pow 2) fun x ↦ by positivity)
  exact Continuous.if_le hc1 continuous_const continuous_const continuous_id fun x hx ↦ by
    have hx0 : x = 0 := hx.symm; subst hx0; simp

/-- `grazingNonnegField r K` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_grazingNonnegField (r K : ℝ) :
    LocallyLipschitz (grazingNonnegField r K) :=
  (contDiff_one_grazingNonnegField r K).locallyLipschitz

/-- Coercive decay of `grazingNonnegField r K` to `-∞` as `x → +∞` for `r > 0` and `K > 0`. -/
theorem exists_gt_grazingNonnegField_le_neg {r K : ℝ} (hr : 0 < r) (hK : 0 < K) (a : ℝ) :
    ∀ ρ ≥ (0 : ℝ), ∃ xPlus > a, ∀ x ≥ xPlus, grazingNonnegField r K x ≤ -ρ := fun ρ hρ ↦ by
  refine ⟨max (a + 1) (2 * K + ρ / r), lt_of_lt_of_le (by linarith) (le_max_left _ _),
    fun x hx ↦ ?_⟩
  have hx_ge : 2 * K + ρ / r ≤ x := (le_max_right _ _).trans hx
  have hρr_nn : 0 ≤ ρ / r := div_nonneg hρ hr.le
  have hx_nn : 0 ≤ x := by linarith
  rw [grazingNonnegField_of_nonneg r K hx_nn, grazingField_apply]
  have h1 : 1 - x / K ≤ -1 := by linarith [(le_div_iff₀ hK).mpr (by linarith : 2 * K ≤ x)]
  have h2 : r * x * (1 - x / K) ≤ -(r * x) := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.le hx_nn); linarith
  have h3 : ρ ≤ r * x := by
    calc ρ = (ρ / r) * r := (div_mul_cancel₀ ρ hr.ne').symm
      _ ≤ x * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = r * x := mul_comm x r
  linarith [show 0 ≤ x ^ 2 / (1 + x ^ 2) by positivity]

/-- Forward completeness of `grazingNonnegField r K` on `ℝ` for `r > 0` and `K > 0`. -/
theorem isForwardComplete_grazingNonnegField {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    IsForwardComplete (grazingNonnegField r K) := by
  have hlip := locallyLipschitz_grazingNonnegField r K
  intro x₀
  rcases le_or_gt x₀ 0 with hx₀ | hx₀
  · refine ⟨fun t ↦ x₀ * Real.exp (r * t), by simp, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
    rw [grazingNonnegField_of_nonpos r K (mul_nonpos_of_nonpos_of_nonneg hx₀ (Real.exp_nonneg _))]
    exact ((((hasDerivAt_id' t).const_mul r).exp.const_mul x₀).congr_deriv
      (by ring)).hasDerivWithinAt
  · let M : ℝ := max x₀ K
    have hM_pos : 0 < M := hK.trans_le (le_max_right _ _)
    obtain ⟨γ, hγ, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap (Ω := univ)
      (K := Icc 0 M) isOpen_univ (locallyLipschitzOn_univ.mpr hlip) isCompact_Icc
      (subset_univ _) ⟨hx₀.le, le_max_left _ _⟩ fun T hT γ hsol t ht ↦ by
        refine ⟨?_, ?_⟩
        · by_contra! hlt
          obtain ⟨τ, hτ, hγτ⟩ := intermediate_value_Icc' ht.1
            (hsol.continuousOn.mono (Icc_subset_Icc_right ht.2))
            ⟨hlt.le, by rw [hsol.apply_zero]; exact hx₀.le⟩
          have hshift : ODE.IsLocalForwardODESol (grazingNonnegField r K) univ 0 (t - τ)
              (fun s ↦ γ (s + τ)) := by
            simpa [hγτ] using (hsol.restrict_Icc ht.1 ht.2).shift hτ
          have hzero : ODE.IsLocalForwardODESol (grazingNonnegField r K) univ 0 (t - τ)
              (fun _ ↦ 0) :=
            ⟨sub_nonneg.mpr hτ.2, rfl, fun _ _ ↦ trivial, fun s _ ↦ by
              rw [grazingNonnegField_zero]; exact (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt⟩
          have heq := ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_univ.mpr hlip)
            hshift hzero ⟨sub_nonneg.mpr hτ.2, le_rfl⟩
          simp only [sub_add_cancel] at heq; exact hlt.ne heq
        · have hctrl : IsControlledTrajectoryOn (grazingNonnegField r K) 0 x₀ T γ := by
            refine ⟨hT, hsol.continuousOn, fun s hs ↦ ?_⟩
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
              (hsol.continuousOn.mono (Icc_subset_Icc_right hs.2))
              (fun τ hτ ↦ hsol.hasDerivAt ⟨hτ.1, hτ.2.trans_le hs.2⟩)
              (((hlip.continuous.comp_continuousOn hsol.continuousOn).mono
                (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
            rw [hsol.apply_zero] at hftc
            calc γ s = x₀ + (γ s - x₀) := by ring
              _ = x₀ + ∫ τ in 0..s, grazingNonnegField r K (γ τ) := by rw [← hftc]
              _ = x₀ + ∫ τ in 0..s, (grazingNonnegField r K (γ τ) + (0 : ℝ → ℝ) τ) := by
                  simp only [Pi.zero_apply, add_zero]
          exact controlledTrajectory_le_of_le_neg_control hlip.continuous le_rfl
            (fun z hz ↦ by
              have hz_nn : 0 ≤ z := hM_pos.le.trans hz
              rw [grazingNonnegField_of_nonneg r K hz_nn, grazingField_apply, neg_zero]
              have h1 : 1 - z / K ≤ 0 :=
                sub_nonpos.mpr ((one_le_div hK).mpr ((le_max_right x₀ K).trans hz))
              linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le hz_nn) h1,
                show 0 ≤ z ^ 2 / (1 + z ^ 2) by positivity])
            (zero_mem_admissibleControls le_rfl T) hctrl le_rfl ht.1 ht.2
            (by rw [hctrl.apply_zero]; exact le_max_left _ _)
    exact ⟨γ, hγ⟩

/-- Nonnegativity preservation `0 ≤ forwardFlow (grazingNonnegField r K) t x` for `r > 0`, `K > 0`,
`t ≥ 0`, and `x ≥ 0`. -/
theorem forwardFlow_grazingNonnegField_nonneg {r K : ℝ} (hr : 0 < r) (hK : 0 < K) {t x : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) : 0 ≤ forwardFlow (grazingNonnegField r K) t x := by
  simpa only [forwardFlow_eq_self_of_apply_eq_zero (locallyLipschitz_grazingNonnegField r K)
    (grazingNonnegField_zero r K) t] using
    monotone_forwardFlow (locallyLipschitz_grazingNonnegField r K)
      (isForwardComplete_grazingNonnegField hr hK) ht hx

private lemma grazing_bistable_attractor_and_basin {r K xu xPlus : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hxu_pos : 0 < xu) (hord : xu < xPlus) (hfxu : grazingField r K xu = 0)
    (hfxp : grazingField r K xPlus = 0) (hf_pos : ∀ x ∈ Ioo xu xPlus, 0 < grazingField r K x)
    (hf_neg : ∀ x > xPlus, grazingField r K x < 0) :
    IsAttractor (grazingNonnegField r K) {xPlus} ∧
      basin (grazingNonnegField r K) {xPlus} = Ioi xu :=
  scalar_isAttractor_and_basin_Ioi (locallyLipschitz_grazingNonnegField r K)
    (isForwardComplete_grazingNonnegField hr hK) hord
    (by rw [grazingNonnegField_of_nonneg r K hxu_pos.le, hfxu])
    (by rw [grazingNonnegField_of_nonneg r K (hxu_pos.trans hord).le, hfxp])
    (fun x hx ↦ by rw [grazingNonnegField_of_nonneg r K (hxu_pos.trans hx.1).le]; exact hf_pos x hx)
    (fun x hx ↦ by
      rw [grazingNonnegField_of_nonneg r K ((hxu_pos.trans hord).trans hx).le]
      exact hf_neg x hx)

/-- In any bistable grazing regime (`0 < xu < xPlus` with `grazingField r K = 0` at `xu, xPlus`,
strictly positive on `(xu, xPlus)`, strictly negative on `(xPlus, ∞)`), `{xPlus}` is a
continuous-time attractor of `grazingNonnegField r K`. -/
theorem isAttractor_grazingNonnegField {r K xu xPlus : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hxu_pos : 0 < xu) (hord : xu < xPlus) (hfxu : grazingField r K xu = 0)
    (hfxp : grazingField r K xPlus = 0)
    (hf_pos : ∀ x ∈ Ioo xu xPlus, 0 < grazingField r K x)
    (hf_neg : ∀ x > xPlus, grazingField r K x < 0) :
    IsAttractor (grazingNonnegField r K) {xPlus} :=
  (grazing_bistable_attractor_and_basin hr hK hxu_pos hord hfxu hfxp hf_pos hf_neg).1

/-- In any bistable grazing regime, the basin of `{xPlus}` under `grazingNonnegField r K` is
`(xu, ∞)`. -/
theorem basin_grazingNonnegField {r K xu xPlus : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hxu_pos : 0 < xu) (hord : xu < xPlus) (hfxu : grazingField r K xu = 0)
    (hfxp : grazingField r K xPlus = 0)
    (hf_pos : ∀ x ∈ Ioo xu xPlus, 0 < grazingField r K x)
    (hf_neg : ∀ x > xPlus, grazingField r K x < 0) :
    basin (grazingNonnegField r K) {xPlus} = Ioi xu :=
  (grazing_bistable_attractor_and_basin hr hK hxu_pos hord hfxu hfxp hf_pos hf_neg).2

private lemma grazingNonnegField_bistable_ext {r K xu xPlus : ℝ} (hxu_pos : 0 < xu)
    (hord : xu < xPlus) (hfxu : grazingField r K xu = 0) (hfxp : grazingField r K xPlus = 0)
    (hf_pos : ∀ x ∈ Ioo xu xPlus, 0 < grazingField r K x)
    (hf_neg : ∀ x > xPlus, grazingField r K x < 0) :
    grazingNonnegField r K xu = 0 ∧ grazingNonnegField r K xPlus = 0 ∧
      (∀ x ∈ Ioo xu xPlus, 0 < grazingNonnegField r K x) ∧
      (∀ x ≥ xPlus, grazingNonnegField r K x ≤ 0) :=
  ⟨by rw [grazingNonnegField_of_nonneg r K hxu_pos.le, hfxu],
    by rw [grazingNonnegField_of_nonneg r K (hxu_pos.trans hord).le, hfxp],
    fun x hx ↦ by rw [grazingNonnegField_of_nonneg r K (hxu_pos.trans hx.1).le]; exact hf_pos x hx,
    fun x hx ↦ hx.eq_or_lt.elim
      (fun h ↦ by rw [← h, grazingNonnegField_of_nonneg r K (hxu_pos.trans hord).le, hfxp])
      (fun hgt ↦ by
        rw [grazingNonnegField_of_nonneg r K ((hxu_pos.trans hord).trans hgt).le]
        exact (hf_neg x hgt).le)⟩

/-- Continuous-intensity formula and strict positivity
`continuousIntensity (grazingNonnegField r K) {xPlus} = sSup (grazingField r K '' Icc xu xPlus) > 0`
in any bistable grazing regime. -/
theorem continuousIntensity_grazingNonnegField {r K xu xPlus : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hxu_pos : 0 < xu) (hord : xu < xPlus) (hfxu : grazingField r K xu = 0)
    (hfxp : grazingField r K xPlus = 0)
    (hf_pos : ∀ x ∈ Ioo xu xPlus, 0 < grazingField r K x)
    (hf_neg : ∀ x > xPlus, grazingField r K x < 0) :
    continuousIntensity (grazingNonnegField r K) {xPlus} =
        sSup (grazingField r K '' Icc xu xPlus) ∧
      0 < continuousIntensity (grazingNonnegField r K) {xPlus} := by
  obtain ⟨hfb, hfa, hpos_ext, _⟩ :=
    grazingNonnegField_bistable_ext hxu_pos hord hfxu hfxp hf_pos hf_neg
  have himg : grazingNonnegField r K '' Icc xu xPlus = grazingField r K '' Icc xu xPlus :=
    image_congr fun x hx ↦ grazingNonnegField_of_nonneg r K (hxu_pos.le.trans hx.1)
  exact ⟨(continuousIntensity_singleton_eq_sSup (locallyLipschitz_grazingNonnegField r K) hord hfb
      hfa hpos_ext (basin_grazingNonnegField hr hK hxu_pos hord hfxu hfxp hf_pos hf_neg)
      (exists_gt_grazingNonnegField_le_neg hr hK xPlus)).trans (congrArg sSup himg),
    (isGreatest_continuousIntensity_singleton (locallyLipschitz_grazingNonnegField r K) hord hfb
      hfa hpos_ext (basin_grazingNonnegField hr hK hxu_pos hord hfxu hfxp hf_pos hf_neg)
      (exists_gt_grazingNonnegField_le_neg hr hK xPlus)).2⟩

/-- Sampling limit `μ_h({xPlus}) / h → μ({xPlus})` and `O(h ^ 2)` superconvergence for May's
grazing model in any bistable regime. -/
theorem isBigO_sampledIntensity_grazingNonnegField {r K xu xPlus : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hxu_pos : 0 < xu) (hord : xu < xPlus) (hfxu : grazingField r K xu = 0)
    (hfxp : grazingField r K xPlus = 0)
    (hf_pos : ∀ x ∈ Ioo xu xPlus, 0 < grazingField r K x)
    (hf_neg : ∀ x > xPlus, grazingField r K x < 0) :
    Tendsto (fun h ↦ sampledIntensity (grazingNonnegField r K) h {xPlus} / h) (𝓝[>] 0)
        (𝓝 (continuousIntensity (grazingNonnegField r K) {xPlus})) ∧
      (fun h ↦ continuousIntensity (grazingNonnegField r K) {xPlus} -
          sampledIntensity (grazingNonnegField r K) h {xPlus} / h) =O[𝓝[>] 0]
        (fun h ↦ h ^ 2) := by
  obtain ⟨hfb, hfa, hpos_ext, hnp_ext⟩ :=
    grazingNonnegField_bistable_ext hxu_pos hord hfxu hfxp hf_pos hf_neg
  have hA := isAttractor_grazingNonnegField hr hK hxu_pos hord hfxu hfxp hf_pos hf_neg
  have hB := basin_grazingNonnegField hr hK hxu_pos hord hfxu hfxp hf_pos hf_neg
  have hD := exists_gt_grazingNonnegField_le_neg hr hK xPlus
  have hc2 : ContDiffOn ℝ 2 (grazingNonnegField r K) (Icc xu xPlus) :=
    ((contDiff_grazingField r K).contDiffOn.of_le (by norm_num)).congr
      fun x hx ↦ grazingNonnegField_of_nonneg r K (hxu_pos.le.trans hx.1)
  exact ⟨tendsto_sampledIntensity_div_nhdsGT_zero (locallyLipschitz_grazingNonnegField r K)
      (isForwardComplete_grazingNonnegField hr hK) hord hfb hfa hpos_ext hnp_ext hA hB hD,
    isBigO_scalar_second_order_convergence (locallyLipschitz_grazingNonnegField r K)
      (isForwardComplete_grazingNonnegField hr hK) hord hfb hfa hpos_ext hnp_ext hA hB hD hc2⟩

/-- Quantitative tipping bound: in any bistable grazing regime, the continuous resilience threshold
satisfies `continuousIntensity (grazingNonnegField r K) {xPlus} ≤ (r + 1) * (xPlus - xu)`. -/
theorem continuousIntensity_grazingNonnegField_le_mul_sub {r K xu xPlus : ℝ} (hr : 0 < r)
    (hK : 0 < K) (hxu_pos : 0 < xu) (hord : xu < xPlus) (hfxu : grazingField r K xu = 0)
    (hfxp : grazingField r K xPlus = 0)
    (hf_pos : ∀ x ∈ Ioo xu xPlus, 0 < grazingField r K x)
    (hf_neg : ∀ x > xPlus, grazingField r K x < 0) :
    continuousIntensity (grazingNonnegField r K) {xPlus} ≤ (r + 1) * (xPlus - xu) := by
  have hxp_lt_K : xPlus < K := by
    by_contra! hge
    have h1 : 1 - xPlus / K ≤ 0 := sub_nonpos.mpr ((one_le_div hK).mpr hge)
    have h2 : r * xPlus * (1 - xPlus / K) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le (hxu_pos.trans hord).le) h1
    rw [grazingField_apply] at hfxp
    have hxp_pos : 0 < xPlus := hxu_pos.trans hord
    linarith [div_pos (sq_pos_of_pos hxp_pos) (by positivity : 0 < 1 + xPlus ^ 2)]
  rw [(continuousIntensity_grazingNonnegField hr hK hxu_pos hord hfxu hfxp hf_pos hf_neg).1]
  refine csSup_le ((nonempty_Icc.mpr hord.le).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hlip_K : LipschitzOnWith ⟨r + 1, by positivity⟩ (grazingField r K) (Icc 0 K) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun z _ ↦ (hasDerivAt_grazingField r K z).differentiableAt) (fun z hz ↦ ?_)
      (convex_Icc 0 K)
    change ‖deriv (grazingField r K) z‖ ≤ r + 1
    rw [(hasDerivAt_grazingField r K z).deriv, Real.norm_eq_abs]
    have hzK : 0 ≤ 2 * z / K ∧ 2 * z / K ≤ 2 :=
      ⟨div_nonneg (by linarith [hz.1]) hK.le, (div_le_iff₀ hK).mpr (by linarith [hz.2])⟩
    have h1 : |r * (1 - 2 * z / K)| ≤ r := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2 : |2 * z / (1 + z ^ 2) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg (by linarith [hz.1]) (by positivity))]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (z - 1), sq_nonneg z]) (by positivity)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hdist := hlip_K.dist_le_mul x ⟨hxu_pos.le.trans hx.1, hx.2.trans hxp_lt_K.le⟩
    xu ⟨hxu_pos.le, hord.le.trans hxp_lt_K.le⟩
  simp only [Real.dist_eq, hfxu, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hdist
  change |grazingField r K x| ≤ (r + 1) * (x - xu) at hdist
  exact (le_abs_self _).trans (hdist.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hx.2 xu) (by positivity)))

private lemma grazingField_half_ten_factor (x : ℝ) :
    grazingField (1 / 2) 10 x = -x * (x - 2) * (x ^ 2 - 8 * x + 5) / (20 * (1 + x ^ 2)) := by
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  rw [grazingField_apply]; field_simp [hden]; ring

/-- Concrete verification of the representative bistable regime `(r = 1 / 2, K = 10)`: exact roots
`xu = 2` and `xPlus = 4 + √11 ∈ (7.316, 7.317)`, attractor `{4 + √11}` with basin `(2, ∞)`,
strictly positive continuous intensity (`> 1 / 4`), and `O(h ^ 2)` sampled convergence. -/
theorem continuousIntensity_grazingNonnegField_half_ten_pos :
    grazingField (1 / 2) 10 2 = 0 ∧
      grazingField (1 / 2) 10 (4 + Real.sqrt 11) = 0 ∧
      (7.316 : ℝ) < 4 + Real.sqrt 11 ∧ 4 + Real.sqrt 11 < (7.317 : ℝ) ∧
      IsAttractor (grazingNonnegField (1 / 2) 10) {4 + Real.sqrt 11} ∧
      basin (grazingNonnegField (1 / 2) 10) {4 + Real.sqrt 11} = Ioi 2 ∧
      1 / 4 < continuousIntensity (grazingNonnegField (1 / 2) 10) {4 + Real.sqrt 11} ∧
      (fun h ↦ continuousIntensity (grazingNonnegField (1 / 2) 10) {4 + Real.sqrt 11} -
          sampledIntensity (grazingNonnegField (1 / 2) 10) h {4 + Real.sqrt 11} / h) =O[𝓝[>] 0]
        (fun h ↦ h ^ 2) := by
  have hs_lo : (3.316 : ℝ) < Real.sqrt 11 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.316)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3.316 : ℝ) ^ 2 < 11)
  have hs_hi : Real.sqrt 11 < (3.317 : ℝ) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.317)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (11 : ℝ) < 3.317 ^ 2)
  have hquad_fac : ∀ x : ℝ,
      x ^ 2 - 8 * x + 5 = (x - (4 - Real.sqrt 11)) * (x - (4 + Real.sqrt 11)) := fun x ↦ by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
  have hf2 : grazingField (1 / 2) 10 2 = 0 := by rw [grazingField_half_ten_factor]; ring
  have hfxp : grazingField (1 / 2) 10 (4 + Real.sqrt 11) = 0 := by
    rw [grazingField_half_ten_factor, hquad_fac]; ring
  have hf_pos : ∀ x ∈ Ioo (2 : ℝ) (4 + Real.sqrt 11), 0 < grazingField (1 / 2) 10 x :=
    fun x hx ↦ by
      rw [grazingField_half_ten_factor, hquad_fac]
      have h1 : 0 < x * (x - 2) := mul_pos (by linarith [hx.1]) (sub_pos.mpr hx.1)
      have h2 : (x - (4 - Real.sqrt 11)) * (x - (4 + Real.sqrt 11)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith [hx.1, hs_lo]) (sub_neg.mpr hx.2)
      exact div_pos (by nlinarith) (by positivity)
  have hf_neg : ∀ x > 4 + Real.sqrt 11, grazingField (1 / 2) 10 x < 0 := fun x hx ↦ by
    rw [grazingField_half_ten_factor, hquad_fac]
    have h1 : 0 < x * (x - 2) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < (x - (4 - Real.sqrt 11)) * (x - (4 + Real.sqrt 11)) :=
      mul_pos (by linarith) (sub_pos.mpr hx)
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hK : (0 : ℝ) < 10 := by norm_num
  have hxu : (0 : ℝ) < 2 := by norm_num
  have hord : (2 : ℝ) < 4 + Real.sqrt 11 := by linarith
  have hμ_gt : 1 / 4 < continuousIntensity (grazingNonnegField (1 / 2) 10)
      {4 + Real.sqrt 11} := by
    rw [(continuousIntensity_grazingNonnegField hr hK hxu hord hf2 hfxp hf_pos hf_neg).1]
    have h4_mem : (4 : ℝ) ∈ Icc 2 (4 + Real.sqrt 11) := ⟨by norm_num, by linarith⟩
    have hf4 : (1 / 4 : ℝ) < grazingField (1 / 2) 10 4 := by rw [grazingField_apply]; norm_num
    exact hf4.trans_le (le_csSup
      (isCompact_Icc.image (contDiff_grazingField (1 / 2) 10).continuous).bddAbove ⟨4, h4_mem, rfl⟩)
  exact ⟨hf2, hfxp, by linarith, by linarith,
    isAttractor_grazingNonnegField hr hK hxu hord hf2 hfxp hf_pos hf_neg,
    basin_grazingNonnegField hr hK hxu hord hf2 hfxp hf_pos hf_neg, hμ_gt,
    (isBigO_sampledIntensity_grazingNonnegField hr hK hxu hord hf2 hfxp hf_pos hf_neg).2⟩

/-- Positive-equilibrium bifurcation curve `g(x) = 10 * x / ((10 - x) * (1 + x ^ 2))` of May's
`K = 10` grazing model on `(0, 10)`. -/
def grazingBifurcationCurve (x : ℝ) : ℝ := 10 * x / ((10 - x) * (1 + x ^ 2))

/-- Function-level defining equality for `grazingBifurcationCurve`. -/
theorem grazingBifurcationCurve_def :
    grazingBifurcationCurve = fun x ↦ 10 * x / ((10 - x) * (1 + x ^ 2)) := by rfl

/-- Pointwise evaluation of `grazingBifurcationCurve`. -/
@[simp, grind =]
theorem grazingBifurcationCurve_apply (x : ℝ) :
    grazingBifurcationCurve x = 10 * x / ((10 - x) * (1 + x ^ 2)) := by rfl

private lemma grazingField_ten_eq_mul_sub_curve {r x : ℝ} (hx : x ≠ 10) :
    grazingField r 10 x = x * (1 - x / 10) * (r - grazingBifurcationCurve x) := by
  have h10 : 10 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  rw [grazingField_apply, grazingBifurcationCurve_apply]; field_simp [h10, h1]

private lemma hasDerivAt_grazingBifurcationCurve {x : ℝ} (hx : x < 10) :
    HasDerivAt grazingBifurcationCurve
      (10 * (2 * x ^ 3 - 10 * x ^ 2 + 10) / ((10 - x) * (1 + x ^ 2)) ^ 2) x := by
  rw [grazingBifurcationCurve_def]
  have hden_pos : 0 < (10 - x) * (1 + x ^ 2) := mul_pos (sub_pos.mpr hx) (by positivity)
  have hd_num : HasDerivAt (fun z : ℝ ↦ 10 * z) 10 x := by
    simpa using (hasDerivAt_id' x).const_mul (10 : ℝ)
  have hd_den : HasDerivAt (fun z : ℝ ↦ (10 - z) * (1 + z ^ 2))
      ((-1) * (1 + x ^ 2) + (10 - x) * (2 * x)) x :=
    (((hasDerivAt_const x (10 : ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)).mul
      (((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow 2 x)).congr_deriv (by ring))
  exact (hd_num.div hd_den hden_pos.ne').congr_deriv (by ring)

private lemma exists_saddleNode_state :
    ∃ xStar ∈ Ioo (9 / 2 : ℝ) 5, 2 * xStar ^ 3 - 10 * xStar ^ 2 + 10 = 0 := by
  let Q : ℝ → ℝ := fun x ↦ 2 * x ^ 3 - 10 * x ^ 2 + 10
  have hmem : (0 : ℝ) ∈ Icc (Q (9 / 2)) (Q 5) := by dsimp [Q]; norm_num
  obtain ⟨xStar, hxStar, hQx⟩ := intermediate_value_Icc (by norm_num : (9 / 2 : ℝ) ≤ 5)
    (by dsimp [Q]; fun_prop : ContinuousOn Q (Icc (9 / 2) 5)) hmem
  refine ⟨xStar, ⟨hxStar.1.lt_of_ne fun h ↦ ?_, hxStar.2.lt_of_ne fun h ↦ ?_⟩, hQx⟩ <;>
    (subst h; dsimp [Q] at hQx; norm_num at hQx)

/-- Exact saddle-node coalescence state `x_* ∈ (9 / 2, 5)` of May's `K = 10` grazing model,
solving `2 * x_* ^ 3 - 10 * x_* ^ 2 + 10 = 0`. -/
def grazingSaddleNodeState : ℝ := exists_saddleNode_state.choose

/-- Saddle-node bifurcation parameter `r_* = grazingBifurcationCurve grazingSaddleNodeState` of
May's `K = 10` grazing model. -/
def grazingSaddleNodeParam : ℝ := grazingBifurcationCurve grazingSaddleNodeState

private lemma grazingSaddleNodeState_spec :
    grazingSaddleNodeState ∈ Ioo (9 / 2 : ℝ) 5 ∧
      2 * grazingSaddleNodeState ^ 3 - 10 * grazingSaddleNodeState ^ 2 + 10 = 0 :=
  exists_saddleNode_state.choose_spec

private lemma strictAnti_and_strictMono_grazingBifurcationCurve :
    StrictAntiOn grazingBifurcationCurve (Icc (3 / 2) grazingSaddleNodeState) ∧
      StrictMonoOn grazingBifurcationCurve (Ici grazingSaddleNodeState ∩ Iio 10) := by
  obtain ⟨hxStar, hQxStar⟩ := grazingSaddleNodeState_spec
  let Q : ℝ → ℝ := fun x ↦ 2 * x ^ 3 - 10 * x ^ 2 + 10
  have hdQ : ∀ x, HasDerivAt Q (2 * x * (3 * x - 10)) x := fun x ↦
    ((((hasDerivAt_pow 3 x).const_mul 2).fun_sub ((hasDerivAt_pow 2 x).const_mul 10)).fun_add
      (hasDerivAt_const x 10)).congr_deriv (by ring)
  have hQ_anti : AntitoneOn Q (Icc (3 / 2) (10 / 3)) := by
    have hneg_anti : MonotoneOn (fun x ↦ -Q x) (Icc (3 / 2) (10 / 3)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ ↦ (hdQ x).neg.continuousAt.continuousWithinAt)
        (fun x _ ↦ (hdQ x).neg.differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hdQ x).fun_neg.deriv]; nlinarith [hx.1, hx.2])
    exact fun x hx y hy hxy ↦ neg_le_neg_iff.mp (hneg_anti hx hy hxy)
  have hQ_mono : StrictMonoOn Q (Ici (10 / 3)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x _ ↦ (hdQ x).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hdQ x).deriv]; nlinarith [hx.out])
  have hQ_neg : ∀ x ∈ Ioo (3 / 2) grazingSaddleNodeState, Q x < 0 := fun x hx ↦ by
    rcases le_or_gt x (10 / 3) with hle | hgt
    · calc Q x ≤ Q (3 / 2) := hQ_anti ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hle⟩ hx.1.le
        _ < 0 := by dsimp [Q]; norm_num
    · have hxStar_ge : (10 / 3 : ℝ) ≤ grazingSaddleNodeState := by linarith [hxStar.1]
      calc Q x < Q grazingSaddleNodeState :=
          hQ_mono (mem_Ici.mpr hgt.le) (mem_Ici.mpr hxStar_ge) hx.2
        _ = 0 := hQxStar
  have hQ_pos : ∀ x > grazingSaddleNodeState, 0 < Q x := fun x hx ↦ by
    have hxStar_ge : (10 / 3 : ℝ) ≤ grazingSaddleNodeState := by linarith [hxStar.1]
    calc (0 : ℝ) = Q grazingSaddleNodeState := hQxStar.symm
      _ < Q x := hQ_mono (mem_Ici.mpr hxStar_ge) (mem_Ici.mpr (hxStar_ge.trans hx.le)) hx
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x hx ↦ (hasDerivAt_grazingBifurcationCurve (by linarith [hx.2, hxStar.2]))
        |>.continuousAt.continuousWithinAt) (fun x hx ↦ ?_),
    strictMonoOn_of_deriv_pos ((convex_Ici _).inter (convex_Iio _))
      (fun x hx ↦ (hasDerivAt_grazingBifurcationCurve hx.2).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_)⟩
  · rw [interior_Icc] at hx
    rw [(hasDerivAt_grazingBifurcationCurve (by linarith [hx.2, hxStar.2])).deriv]
    exact div_neg_of_neg_of_pos (by linarith [hQ_neg x hx])
      (sq_pos_of_pos (mul_pos (by linarith [hx.2, hxStar.2]) (by positivity)))
  · rw [interior_inter, interior_Ici, interior_Iio] at hx
    rw [(hasDerivAt_grazingBifurcationCurve hx.2).deriv]
    exact div_pos (by linarith [hQ_pos x hx.1])
      (sq_pos_of_pos (mul_pos (sub_pos.mpr hx.2) (by positivity)))

/-- Bounds `0 < grazingSaddleNodeParam < 1 / 2` confirming that `r = 1 / 2` lies strictly above the
saddle-node tipping point `r_*`. -/
theorem grazingSaddleNodeParam_mem_Ioo :
    0 < grazingSaddleNodeParam ∧ grazingSaddleNodeParam < 1 / 2 := by
  obtain ⟨hxStar, _⟩ := grazingSaddleNodeState_spec
  refine ⟨by
    dsimp only [grazingSaddleNodeParam, grazingBifurcationCurve]
    exact div_pos (by linarith [hxStar.1]) (mul_pos (by linarith [hxStar.2]) (by positivity)), ?_⟩
  have h2 : grazingBifurcationCurve 2 = 1 / 2 := by norm_num [grazingBifurcationCurve]
  rw [← h2]
  exact strictAnti_and_strictMono_grazingBifurcationCurve.1
    ⟨by norm_num, by linarith [hxStar.1]⟩ ⟨by linarith [hxStar.1], le_rfl⟩ (by linarith [hxStar.1])

private lemma exists_bistable_equilibria_of_mem_Ioo {r : ℝ}
    (hr : r ∈ Ioo grazingSaddleNodeParam (1 / 2)) :
    ∃ xu ∈ Ioo (2 : ℝ) grazingSaddleNodeState,
      ∃ xPlus ∈ Ioo grazingSaddleNodeState 9,
        grazingBifurcationCurve xu = r ∧ grazingBifurcationCurve xPlus = r := by
  obtain ⟨hxStar, _⟩ := grazingSaddleNodeState_spec
  have hg2 : grazingBifurcationCurve 2 = 1 / 2 := by norm_num [grazingBifurcationCurve]
  obtain ⟨xu, hxu, hgxu⟩ := intermediate_value_Icc' (by linarith [hxStar.1])
    (fun x hx ↦ (hasDerivAt_grazingBifurcationCurve (by linarith [hx.2, hxStar.2]))
      |>.continuousAt.continuousWithinAt)
    ⟨hr.1.le, hg2 ▸ hr.2.le⟩
  have hg9 : (1 / 2 : ℝ) < grazingBifurcationCurve 9 := by norm_num [grazingBifurcationCurve]
  obtain ⟨xPlus, hxp, hgxp⟩ := intermediate_value_Icc (by linarith [hxStar.2])
    (fun x hx ↦ (hasDerivAt_grazingBifurcationCurve (by linarith [hx.2]))
      |>.continuousAt.continuousWithinAt)
    ⟨hr.1.le, (hr.2.trans hg9).le⟩
  refine ⟨xu, ⟨hxu.1.lt_of_ne fun h ↦ by rw [← h, hg2] at hgxu; exact hr.2.ne' hgxu,
      hxu.2.lt_of_ne fun h ↦ by rw [h] at hgxu; exact hr.1.ne hgxu⟩,
    xPlus, ⟨hxp.1.lt_of_ne fun h ↦ by rw [← h] at hgxp; exact hr.1.ne hgxp,
      hxp.2.lt_of_ne fun h ↦ by rw [h] at hgxp; exact (hgxp ▸ hr.2.trans hg9).ne rfl⟩,
    hgxu, hgxp⟩

/-- Unstable separator branch `x_u(r)` of May's `K = 10` grazing model for
`r ∈ (grazingSaddleNodeParam, 1 / 2)`. -/
def grazingUnstableEq (r : ℝ) : ℝ := by
  classical exact if hr : r ∈ Ioo grazingSaddleNodeParam (1 / 2) then
    (exists_bistable_equilibria_of_mem_Ioo hr).choose else grazingSaddleNodeState

/-- Upper vegetated attractor branch `x_+(r)` of May's `K = 10` grazing model for
`r ∈ (grazingSaddleNodeParam, 1 / 2)`. -/
def grazingUpperEq (r : ℝ) : ℝ := by
  classical exact if hr : r ∈ Ioo grazingSaddleNodeParam (1 / 2) then
    (exists_bistable_equilibria_of_mem_Ioo hr).choose_spec.2.choose else grazingSaddleNodeState

/-- Full bistability of `(grazingUnstableEq r, grazingUpperEq r)` for every
`r ∈ (grazingSaddleNodeParam, 1 / 2)` and coalescence + vanishing resilience threshold
`continuousIntensity (grazingNonnegField r 10) {grazingUpperEq r} → 0` as
`r → grazingSaddleNodeParam⁺`. -/
theorem tendsto_continuousIntensity_grazing_saddleNode :
    (∀ r ∈ Ioo grazingSaddleNodeParam (1 / 2),
      IsAttractor (grazingNonnegField r 10) {grazingUpperEq r} ∧
        basin (grazingNonnegField r 10) {grazingUpperEq r} = Ioi (grazingUnstableEq r) ∧
        0 < continuousIntensity (grazingNonnegField r 10) {grazingUpperEq r}) ∧
    Tendsto grazingUnstableEq (𝓝[>] grazingSaddleNodeParam) (𝓝 grazingSaddleNodeState) ∧
    Tendsto grazingUpperEq (𝓝[>] grazingSaddleNodeParam) (𝓝 grazingSaddleNodeState) ∧
    Tendsto (fun r ↦ continuousIntensity (grazingNonnegField r 10) {grazingUpperEq r})
      (𝓝[>] grazingSaddleNodeParam) (𝓝 0) := by
  obtain ⟨hxStar, _⟩ := grazingSaddleNodeState_spec
  obtain ⟨hanti, hmono⟩ := strictAnti_and_strictMono_grazingBifurcationCurve
  obtain ⟨hrStar_pos, hrStar_lt⟩ := grazingSaddleNodeParam_mem_Ioo
  have hbist : ∀ r ∈ Ioo grazingSaddleNodeParam (1 / 2),
      grazingUnstableEq r ∈ Ioo (2 : ℝ) grazingSaddleNodeState ∧
        grazingUpperEq r ∈ Ioo grazingSaddleNodeState 9 ∧
        grazingBifurcationCurve (grazingUnstableEq r) = r ∧
        grazingBifurcationCurve (grazingUpperEq r) = r ∧
        grazingField r 10 (grazingUnstableEq r) = 0 ∧
        grazingField r 10 (grazingUpperEq r) = 0 ∧
        (∀ x ∈ Ioo (grazingUnstableEq r) (grazingUpperEq r), 0 < grazingField r 10 x) ∧
        (∀ x > grazingUpperEq r, grazingField r 10 x < 0) := fun r hr ↦ by
    have hxu_spec : grazingUnstableEq r ∈ Ioo (2 : ℝ) grazingSaddleNodeState ∧
        grazingUpperEq r ∈ Ioo grazingSaddleNodeState 9 ∧
        grazingBifurcationCurve (grazingUnstableEq r) = r ∧
        grazingBifurcationCurve (grazingUpperEq r) = r := by
      classical dsimp only [grazingUnstableEq, grazingUpperEq]; simp only [hr, ↓reduceDIte]
      exact ⟨(exists_bistable_equilibria_of_mem_Ioo hr).choose_spec.1,
        (exists_bistable_equilibria_of_mem_Ioo hr).choose_spec.2.choose_spec.1,
        (exists_bistable_equilibria_of_mem_Ioo hr).choose_spec.2.choose_spec.2.1,
        (exists_bistable_equilibria_of_mem_Ioo hr).choose_spec.2.choose_spec.2.2⟩
    rcases hxu_spec with ⟨hxu_oo, hxp_oo, hgxu, hgxp⟩
    have hfxu : grazingField r 10 (grazingUnstableEq r) = 0 := by
      rw [grazingField_ten_eq_mul_sub_curve (by linarith [hxu_oo.2, hxStar.2]), hgxu, sub_self,
        mul_zero]
    have hfxp : grazingField r 10 (grazingUpperEq r) = 0 := by
      rw [grazingField_ten_eq_mul_sub_curve (by linarith [hxp_oo.2]), hgxp, sub_self, mul_zero]
    refine ⟨hxu_oo, hxp_oo, hgxu, hgxp, hfxu, hfxp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [grazingField_ten_eq_mul_sub_curve (by linarith [hx.2, hxp_oo.2])]
      have hfac : 0 < x * (1 - x / 10) :=
        mul_pos (by linarith [hx.1, hxu_oo.1]) (by linarith [hx.2, hxp_oo.2])
      have hcurve_lt : grazingBifurcationCurve x < r := by
        rcases le_or_gt x grazingSaddleNodeState with hle | hgt
        · rw [← hgxu]
          exact hanti ⟨by linarith [hxu_oo.1], hxu_oo.2.le⟩
            ⟨by linarith [hx.1, hxu_oo.1], hle⟩ hx.1
        · have hx_lt10 : x < 10 := by linarith [hx.2, hxp_oo.2]
          have hxp_lt10 : grazingUpperEq r < 10 := by linarith [hxp_oo.2]
          rw [← hgxp]
          exact hmono ⟨hgt.le, hx_lt10⟩ ⟨hxp_oo.1.le, hxp_lt10⟩ hx.2
      exact mul_pos hfac (sub_pos.mpr hcurve_lt)
    · rcases lt_or_ge x 10 with hlt10 | hge10
      · rw [grazingField_ten_eq_mul_sub_curve hlt10.ne]
        have hfac : 0 < x * (1 - x / 10) :=
          mul_pos (by linarith [hx, hxp_oo.1, hxStar.1]) (by linarith)
        have hcurve_gt : r < grazingBifurcationCurve x := by
          have hxp_lt10 : grazingUpperEq r < 10 := by linarith [hxp_oo.2]
          rw [← hgxp]
          exact hmono ⟨hxp_oo.1.le, hxp_lt10⟩ ⟨hxp_oo.1.le.trans hx.le, hlt10⟩ hx
        exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr hcurve_gt)
      · rw [grazingField_apply]
        have hr_pos : 0 < r := hrStar_pos.trans hr.1
        have h1 : 1 - x / 10 ≤ 0 := by linarith
        have h2 : r * x * (1 - x / 10) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr_pos.le (by linarith)) h1
        linarith [show 0 < x ^ 2 / (1 + x ^ 2) by positivity]
  have hlim_xu : Tendsto grazingUnstableEq (𝓝[>] grazingSaddleNodeParam)
      (𝓝 grazingSaddleNodeState) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := min (grazingSaddleNodeState - 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith [hxStar.1]) (half_pos hε)
    have hδ_le : δ ≤ grazingSaddleNodeState - 2 := min_le_left _ _
    let rHi : ℝ := min (1 / 2) (grazingBifurcationCurve (grazingSaddleNodeState - δ))
    have hrHi_gt : grazingSaddleNodeParam < rHi := lt_min hrStar_lt <|
      hanti ⟨by linarith, by linarith⟩ ⟨by linarith [hxStar.1], le_rfl⟩ (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hrHi_gt] with r hr
    obtain ⟨hxu_oo, _, hgxu, _, _⟩ := hbist r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hg_lt : grazingBifurcationCurve (grazingUnstableEq r) <
        grazingBifurcationCurve (grazingSaddleNodeState - δ) :=
      hgxu.symm ▸ hr.2.trans_le (min_le_right _ _)
    have hgt_sub : grazingSaddleNodeState - δ < grazingUnstableEq r := by
      by_contra! hle
      exact hg_lt.not_ge <| hanti.antitoneOn
        ⟨by linarith [hxu_oo.1], hxu_oo.2.le⟩ ⟨by linarith, by linarith⟩ hle
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxu_oo.2)]
    linarith [min_le_right (grazingSaddleNodeState - 2) (ε / 2)]
  have hlim_xp : Tendsto grazingUpperEq (𝓝[>] grazingSaddleNodeParam)
      (𝓝 grazingSaddleNodeState) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ : ℝ := min (9 - grazingSaddleNodeState) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith [hxStar.2]) (half_pos hε)
    have hδ_le : δ ≤ 9 - grazingSaddleNodeState := min_le_left _ _
    have hδ_lt_10 : grazingSaddleNodeState + δ < 10 := by linarith [hxStar.2]
    let rHi : ℝ := min (1 / 2) (grazingBifurcationCurve (grazingSaddleNodeState + δ))
    have hxStar_add : grazingSaddleNodeState < grazingSaddleNodeState + δ := by linarith
    have hrHi_gt : grazingSaddleNodeParam < rHi := lt_min hrStar_lt <|
      hmono ⟨le_rfl, hxStar.2.trans (by norm_num)⟩ ⟨hxStar_add.le, hδ_lt_10⟩ hxStar_add
    filter_upwards [Ioo_mem_nhdsGT hrHi_gt] with r hr
    obtain ⟨_, hxp_oo, _, hgxp, _⟩ := hbist r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hg_lt : grazingBifurcationCurve (grazingUpperEq r) <
        grazingBifurcationCurve (grazingSaddleNodeState + δ) :=
      hgxp.symm ▸ hr.2.trans_le (min_le_right _ _)
    have hlt_add : grazingUpperEq r < grazingSaddleNodeState + δ := by
      by_contra! hge
      exact hg_lt.not_ge <| hmono.monotoneOn ⟨hxStar_add.le, hδ_lt_10⟩
        ⟨hxp_oo.1.le, hxp_oo.2.trans (by norm_num)⟩ hge
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxp_oo.1)]
    linarith [min_le_right (9 - grazingSaddleNodeState) (ε / 2)]
  refine ⟨fun r hr ↦ ?_, hlim_xu, hlim_xp, ?_⟩
  · obtain ⟨hxu_oo, hxp_oo, _, _, hfxu, hfxp, hf_pos, hf_neg⟩ := hbist r hr
    have hr_pos : 0 < r := hrStar_pos.trans hr.1
    have hord : grazingUnstableEq r < grazingUpperEq r := hxu_oo.2.trans hxp_oo.1
    exact ⟨isAttractor_grazingNonnegField hr_pos (by norm_num) (by linarith [hxu_oo.1]) hord
        hfxu hfxp hf_pos hf_neg,
      basin_grazingNonnegField hr_pos (by norm_num) (by linarith [hxu_oo.1]) hord
        hfxu hfxp hf_pos hf_neg,
      (continuousIntensity_grazingNonnegField hr_pos (by norm_num) (by linarith [hxu_oo.1]) hord
        hfxu hfxp hf_pos hf_neg).2⟩
  · refine squeeze_zero' (Eventually.of_forall fun r ↦ by
        rw [continuousIntensity_def]; exact ENNReal.toReal_nonneg) ?_
      (by simpa using (hlim_xp.sub hlim_xu).const_mul (3 / 2 : ℝ))
    filter_upwards [Ioo_mem_nhdsGT hrStar_lt] with r hr
    obtain ⟨hxu_oo, hxp_oo, _, _, hfxu, hfxp, hf_pos, hf_neg⟩ := hbist r hr
    have hord : grazingUnstableEq r < grazingUpperEq r := hxu_oo.2.trans hxp_oo.1
    exact (continuousIntensity_grazingNonnegField_le_mul_sub (hrStar_pos.trans hr.1) (by norm_num)
      (by linarith [hxu_oo.1]) hord hfxu hfxp hf_pos hf_neg).trans
      (mul_le_mul_of_nonneg_right (by linarith [hr.2]) (sub_nonneg.mpr hord.le))

end MayGrazingModel

end Papers.arxiv_2608_02933
