module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, "Sharp Capacity Estimates
   and Volume Growth for Fractional Sobolev Spaces", arXiv:2610.24752,
   https://arxiv.org/abs/2610.24752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MetricMeasure.ReverseDoubling
public import Mathlib.MeasureTheory.Function.EssSup
public import TauCeti.Topology.MetricSpace.Length

/-!
# Core Definitions for Fractional Sobolev Capacities on Metric Measure Spaces

This module defines the mixed-norm homogeneous fractional Sobolev energy `[u]_{W^s_{p,q}(X)}^p`,
the admissibility predicate and relative capacity `cap_{s,p,q}(E, Ω)`, global capacity
`cap_{s,p,q}(E, X)`, medians `m_u(E)`, the dyadic sum `(D1)` and repaired dyadic tail condition
`(D2)`, and the upper and repaired reverse `η`-annular decay properties used in
`arxiv-2610.24752`, together with their measurability, open-ball doubling helpers, and basic
structural API under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_24752.divQ`, `Papers.arxiv_2610_24752.oneSubDivQ`: guarded exponent
  ratios `p / q` and `1 - p / q` for `q ∈ (0, ∞]`.
* `Papers.arxiv_2610_24752.fracKernel`, `Papers.arxiv_2610_24752.fracInner`,
  `Papers.arxiv_2610_24752.fracEnergy`, `Papers.arxiv_2610_24752.inWspq`: mixed-norm
  fractional Sobolev kernel, inner `L^q` quantity (using `essSup` at `q = ∞`), total
  `W^s_{p,q}` energy in `ℝ≥0∞`, and `Ẇ^s_{p,q}(X)` membership.
* `Papers.arxiv_2610_24752.measurable_fracInner`,
  `Papers.arxiv_2610_24752.measurable_fracEnergyIntegrand`: Borel measurability of inner and
  outer integrands for all `q ∈ (0, ∞]` on metric Borel measure spaces with open-positive
  boundedly finite measures.
* `Papers.arxiv_2610_24752.IsCapAdmissible`, `Papers.arxiv_2610_24752.relCap`,
  `Papers.arxiv_2610_24752.globalCap`: relative capacity `cap_{s,p,q}(E, Ω)` and bounded-support
  global capacity `cap_{s,p,q}(E, X)`.
* `Papers.arxiv_2610_24752.median`: median `m_u(E)` on finite-positive-measure sets.
* `Papers.arxiv_2610_24752.dyadicSum`, `Papers.arxiv_2610_24752.HasDyadicTail`: dyadic
  condition `(D1)` and repaired dyadic tail condition `(D2)`.
* `Papers.arxiv_2610_24752.HasUpperAnnularDecay`,
  `Papers.arxiv_2610_24752.HasReverseAnnularDecay`: upper and repaired reverse `η`-annular
  decay properties and outer-shell consequences.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

/-! ### 1. Guarded Exponent Helpers -/

/-- Guarded quotient `p / q` for `q : ℝ≥0∞` (`0` when `q = ⊤`). -/
noncomputable def divQ (p : ℝ) (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 0 else p / q.toReal

theorem divQ_def (p : ℝ) (q : ℝ≥0∞) :
    divQ p q = if q = ⊤ then 0 else p / q.toReal := by
  unfold divQ; rfl

@[simp]
theorem divQ_top (p : ℝ) : divQ p ⊤ = 0 := by
  simp [divQ]

@[simp]
theorem divQ_of_ne_top {p : ℝ} {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    divQ p q = p / q.toReal := by
  simp [divQ, hq]

/-- Guarded exponent `1 - p / q` for `q : ℝ≥0∞` (`1` when `q = ⊤`). -/
noncomputable def oneSubDivQ (p : ℝ) (q : ℝ≥0∞) : ℝ :=
  1 - divQ p q

theorem oneSubDivQ_def (p : ℝ) (q : ℝ≥0∞) :
    oneSubDivQ p q = 1 - divQ p q := by
  unfold oneSubDivQ; rfl

@[simp]
theorem oneSubDivQ_top (p : ℝ) : oneSubDivQ p ⊤ = 1 := by
  simp [oneSubDivQ]

@[simp]
theorem oneSubDivQ_of_ne_top {p : ℝ} {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    oneSubDivQ p q = 1 - p / q.toReal := by
  simp [oneSubDivQ, hq]

theorem divQ_nonneg {p : ℝ} {q : ℝ≥0∞} (hp : 0 ≤ p) : 0 ≤ divQ p q := by
  by_cases hq : q = ⊤
  · simp [hq]
  · simp [hq, div_nonneg hp ENNReal.toReal_nonneg]

theorem oneSubDivQ_pos_of_lt {p : ℝ} {q : ℝ≥0∞} (hp : 0 < p) (hpq : ENNReal.ofReal p < q) :
    0 < oneSubDivQ p q := by
  by_cases hq : q = ⊤
  · simp [hq]
  · rw [oneSubDivQ_of_ne_top hq, sub_pos, div_lt_one]
    · have hlt := ENNReal.toReal_strict_mono hq hpq
      rwa [ENNReal.toReal_ofReal hp.le] at hlt
    · have hpos := lt_trans (ENNReal.ofReal_pos.mpr hp) hpq
      exact ENNReal.toReal_pos hpos.ne' hq

theorem oneSubDivQ_nonpos_of_le {p : ℝ} {q : ℝ≥0∞} (hq0 : 0 < q) (hqp : q ≤ ENNReal.ofReal p) :
    oneSubDivQ p q ≤ 0 := by
  have hq : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hqp
  rw [oneSubDivQ_of_ne_top hq, sub_nonpos, one_le_div (ENNReal.toReal_pos hq0.ne' hq)]
  have hp0 : 0 ≤ p := by
    by_contra! hp
    have hbot : ENNReal.ofReal p = 0 := ENNReal.ofReal_of_nonpos hp.le
    rw [hbot] at hqp
    exact (not_lt_of_ge hqp) hq0
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hqp
  rwa [ENNReal.toReal_ofReal hp0] at hle

/-! ### 2. Mixed-Norm Fractional Sobolev Energy and Measurability -/

section Energy

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Pointwise fractional difference quotient kernel for finite `q : ℝ` (`0` when `dist x y = 0` or
`u x = u y`). -/
noncomputable def fracKernel (μ : Measure X) (s q : ℝ) (u : X → ℝ) (x y : X) : ℝ≥0∞ :=
  if dist x y = 0 ∨ u x = u y then 0
  else ENNReal.ofReal (|u x - u y| ^ q) /
    (ENNReal.ofReal (dist x y ^ (s * q)) * μ (ball x (dist x y)))

theorem fracKernel_def (μ : Measure X) (s q : ℝ) (u : X → ℝ) (x y : X) :
    fracKernel μ s q u x y =
      if dist x y = 0 ∨ u x = u y then 0
      else ENNReal.ofReal (|u x - u y| ^ q) /
        (ENNReal.ofReal (dist x y ^ (s * q)) * μ (ball x (dist x y))) := by
  unfold fracKernel; rfl

@[simp]
theorem fracKernel_self (μ : Measure X) (s q : ℝ) (u : X → ℝ) (x : X) :
    fracKernel μ s q u x x = 0 := by
  simp [fracKernel]

theorem fracKernel_of_dist_pos {μ : Measure X} {s q : ℝ} (hq : 0 < q) {u : X → ℝ} {x y : X}
    (hxy : 0 < dist x y) :
    fracKernel μ s q u x y = ENNReal.ofReal (|u x - u y| ^ q) /
      (ENNReal.ofReal (dist x y ^ (s * q)) * μ (ball x (dist x y))) := by
  by_cases hu : u x = u y
  · simp [fracKernel, hu, Real.zero_rpow hq.ne']
  · simp [fracKernel, hxy.ne', hu]

@[simp]
theorem fracKernel_const (μ : Measure X) (s q c : ℝ) (x y : X) :
    fracKernel μ s q (fun _ ↦ c) x y = 0 := by
  simp [fracKernel]

theorem fracKernel_congr {μ : Measure X} {s q : ℝ} {u v : X → ℝ} (huv : ∀ x, u x = v x) :
    fracKernel μ s q u = fracKernel μ s q v := by
  ext x y
  simp [fracKernel, huv x, huv y]

/-- Inner `L^q` functional at `x : X`: `(∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) ^ (1 / q.toReal)`
for finite `q ∈ (0, ∞)`, and `essSup (y ↦ |u x - u y| / dist x y ^ s) μ` when `q = ⊤`. -/
noncomputable def fracInner (μ : Measure X) (s : ℝ) (q : ℝ≥0∞) (u : X → ℝ) (x : X) : ℝ≥0∞ :=
  if q = ⊤ then
    essSup (fun y ↦ if dist x y = 0 then 0 else
      ENNReal.ofReal (|u x - u y| / dist x y ^ s)) μ
  else
    (∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) ^ (1 / q.toReal)

theorem fracInner_def (μ : Measure X) (s : ℝ) (q : ℝ≥0∞) (u : X → ℝ) (x : X) :
    fracInner μ s q u x =
      if q = ⊤ then
        essSup (fun y ↦ if dist x y = 0 then 0 else
          ENNReal.ofReal (|u x - u y| / dist x y ^ s)) μ
      else
        (∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) ^ (1 / q.toReal) := by
  unfold fracInner; rfl

@[simp]
theorem fracInner_top (μ : Measure X) (s : ℝ) (u : X → ℝ) (x : X) :
    fracInner μ s ⊤ u x =
      essSup (fun y ↦ if dist x y = 0 then 0 else
        ENNReal.ofReal (|u x - u y| / dist x y ^ s)) μ := by
  simp [fracInner]

theorem fracInner_of_ne_top (μ : Measure X) (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (u : X → ℝ) (x : X) :
    fracInner μ s q u x = (∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) ^ (1 / q.toReal) := by
  simp [fracInner, hq]

@[simp]
theorem fracInner_const (μ : Measure X) (s : ℝ) {q : ℝ≥0∞} (hq : 0 < q) (c : ℝ) (x : X) :
    fracInner μ s q (fun _ ↦ c) x = 0 := by
  by_cases htop : q = ⊤
  · subst htop
    have h0 : (fun y : X ↦ if dist x y = 0 then (0 : ℝ≥0∞) else
        ENNReal.ofReal (|c - c| / dist x y ^ s)) = fun _ ↦ 0 := by
      ext y; split_ifs <;> simp
    rw [fracInner_top, h0]
    exact essSup_const_bot
  · rw [fracInner_of_ne_top _ _ htop]
    simp only [fracKernel_const, lintegral_zero]
    exact ENNReal.zero_rpow_of_pos (div_pos one_pos (ENNReal.toReal_pos hq.ne' htop))

/-- Total mixed-norm homogeneous fractional Sobolev energy `[u]_{W^s_{p,q}(X)}^p` in `ℝ≥0∞`. -/
noncomputable def fracEnergy (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞) (u : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (fracInner μ s q u x) ^ p ∂μ

theorem fracEnergy_def (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞) (u : X → ℝ) :
    fracEnergy μ s p q u = ∫⁻ x, (fracInner μ s q u x) ^ p ∂μ := by
  unfold fracEnergy; rfl

theorem fracEnergy_eq_lintegral_rpow_of_ne_top (μ : Measure X) (s p : ℝ)
    {q : ℝ≥0∞} (hq : q ≠ ⊤) (u : X → ℝ) :
    fracEnergy μ s p q u =
      ∫⁻ x, (∫⁻ y, fracKernel μ s q.toReal u x y ∂μ) ^ (p / q.toReal) ∂μ := by
  rw [fracEnergy_def]
  refine lintegral_congr fun x ↦ ?_
  rw [fracInner_of_ne_top _ _ hq, ← ENNReal.rpow_mul, one_div_mul_eq_div]

@[simp]
theorem fracEnergy_const (μ : Measure X) (s : ℝ) {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q)
    (c : ℝ) : fracEnergy μ s p q (fun _ ↦ c) = 0 := by
  simp [fracEnergy, fracInner_const μ s hq c, ENNReal.zero_rpow_of_pos hp]

/-- Membership predicate `u ∈ Ẇ^s_{p,q}(X)`: measurable `u : X → ℝ` with finite energy. -/
def inWspq (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞) (u : X → ℝ) : Prop :=
  Measurable u ∧ fracEnergy μ s p q u < ∞

theorem inWspq_def (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞) (u : X → ℝ) :
    inWspq μ s p q u = (Measurable u ∧ fracEnergy μ s p q u < ∞) := by
  unfold inWspq; rfl

@[grind =]
theorem inWspq_iff {μ : Measure X} {s p : ℝ} {q : ℝ≥0∞} {u : X → ℝ} :
    inWspq μ s p q u ↔ Measurable u ∧ fracEnergy μ s p q u < ∞ := by
  unfold inWspq; exact Iff.rfl

end Energy

section Measurability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Joint Borel measurability of `(x, r) ↦ μ (ball x r)` on `X × ℝ` for open-positive,
boundedly finite measures. -/
theorem measurable_measure_ball_prod (μ : Measure X) [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] : Measurable (fun p : X × ℝ ↦ μ (ball p.1 p.2)) := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_isOpenPosMeasure μ
  refine measurable_of_Ioi fun c ↦ IsOpen.measurableSet ?_
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x, r⟩ hmem
  change c < μ (ball x r) at hmem
  have hcov : ball x r = ⋃ k : ℕ, ball x (r - 1 / ((k : ℝ) + 1)) := by
    ext z
    simp only [mem_ball, mem_iUnion]
    refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      exact ⟨k, by linarith⟩
    · have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone (fun k : ℕ ↦ ball x (r - 1 / ((k : ℝ) + 1))) := by
    intro a b hab
    refine ball_subset_ball (sub_le_sub_left ?_ r)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
  rw [hcov, hmono.measure_iUnion] at hmem
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hmem
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨ball x (δ / 2) ×ˢ ball r (δ / 2), fun p hp ↦ ?_,
    isOpen_ball.prod isOpen_ball, mem_ball_self (half_pos hδ), mem_ball_self (half_pos hδ)⟩
  change c < μ (ball p.1 p.2)
  refine hk.trans_le (measure_mono fun z hz ↦ ?_)
  rw [mem_ball] at hz ⊢
  have hpx : dist p.1 x < δ / 2 := hp.1
  have hpr : |p.2 - r| < δ / 2 := by simpa [Real.dist_eq] using hp.2
  have h1 : dist z p.1 ≤ dist z x + dist x p.1 := dist_triangle z x p.1
  have h2 : dist x p.1 = dist p.1 x := dist_comm x p.1
  have h3 : r - δ / 2 < p.2 := by linarith [(abs_lt.mp hpr).1]
  linarith

/-- Joint measurability of `Function.uncurry (fracKernel μ s q u)` for measurable `u : X → ℝ`. -/
theorem measurable_fracKernel (μ : Measure X) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (s q : ℝ) {u : X → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry (fracKernel μ s q u)) := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_isOpenPosMeasure μ
  have hdist : Measurable (fun p : X × X ↦ dist p.1 p.2) := continuous_dist.measurable
  have hball : Measurable (fun p : X × X ↦ μ (ball p.1 (dist p.1 p.2))) :=
    (measurable_measure_ball_prod μ).comp (measurable_fst.prodMk hdist)
  have hux : Measurable (fun p : X × X ↦ u p.1) := hu.comp measurable_fst
  have huy : Measurable (fun p : X × X ↦ u p.2) := hu.comp measurable_snd
  have hcond : MeasurableSet {p : X × X | dist p.1 p.2 = 0 ∨ u p.1 = u p.2} :=
    (measurableSet_eq_fun hdist measurable_const).union (measurableSet_eq_fun hux huy)
  have hfun : Function.uncurry (fracKernel μ s q u) = fun p : X × X ↦
      if dist p.1 p.2 = 0 ∨ u p.1 = u p.2 then 0
      else ENNReal.ofReal (|u p.1 - u p.2| ^ q) /
        (ENNReal.ofReal (dist p.1 p.2 ^ (s * q)) * μ (ball p.1 (dist p.1 p.2))) := by
    ext ⟨x, y⟩; simp [fracKernel_def]
  rw [hfun]
  refine Measurable.ite hcond measurable_const ?_
  have hnum : Measurable (fun p : X × X ↦ ENNReal.ofReal (|u p.1 - u p.2| ^ q)) :=
    ((continuous_abs.measurable.comp (hux.sub huy)).pow_const q).ennreal_ofReal
  have hden : Measurable (fun p : X × X ↦
      ENNReal.ofReal (dist p.1 p.2 ^ (s * q)) * μ (ball p.1 (dist p.1 p.2))) :=
    ((hdist.pow_const (s * q)).ennreal_ofReal).mul hball
  exact hnum.div hden

omit [PseudoMetricSpace X] [BorelSpace X] in
/-- Measurability of `x ↦ essSup (fun y ↦ f (x, y)) μ` for jointly measurable `f : X × X → ℝ≥0∞`.
-/
theorem measurable_essSup_prod (μ : Measure X) [SFinite μ] {f : X × X → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun x : X ↦ essSup (fun y : X ↦ f (x, y)) μ) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hlt_iff : ∀ x : X, c < essSup (fun y : X ↦ f (x, y)) μ ↔
      0 < μ {y : X | c < f (x, y)} := fun x ↦ by
    rw [← not_iff_not, not_lt, not_lt, nonpos_iff_eq_zero]
    constructor
    · intro hle
      have hae : ∀ᵐ y ∂μ, f (x, y) ≤ c := by
        filter_upwards [ae_le_essSup (μ := μ) (f := fun y : X ↦ f (x, y))] with y hy
        exact hy.trans hle
      simpa only [ae_iff, not_le] using hae
    · intro h0
      refine essSup_le_of_ae_le _ (ae_iff.mpr ?_)
      simpa only [not_le] using h0
  have hset : (fun x : X ↦ essSup (fun y : X ↦ f (x, y)) μ) ⁻¹' Ioi c =
      {x : X | 0 < ∫⁻ y : X, ({p : X × X | c < f p}.indicator (fun _ ↦ (1 : ℝ≥0∞))) (x, y)
        ∂μ} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
    rw [hlt_iff x]
    have hmeas_sec : MeasurableSet {y : X | c < f (x, y)} :=
      (hf.comp (measurable_const.prodMk measurable_id)) measurableSet_Ioi
    have hind : (fun y : X ↦ ({p : X × X | c < f p}.indicator (fun _ ↦ (1 : ℝ≥0∞))) (x, y)) =
        {y : X | c < f (x, y)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext y; simp [Set.indicator]
    simp [hind, lintegral_indicator hmeas_sec]
  rw [hset]
  have hind_meas : Measurable (fun p : X × X ↦
      ({p : X × X | c < f p}.indicator (fun _ ↦ (1 : ℝ≥0∞))) p) :=
    Measurable.indicator measurable_const (hf measurableSet_Ioi)
  exact (hind_meas.lintegral_prod_right') measurableSet_Ioi

/-- Measurability of `fracInner μ s q u` for measurable `u : X → ℝ` and all `q : ℝ≥0∞`. -/
theorem measurable_fracInner (μ : Measure X) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (s : ℝ) (q : ℝ≥0∞) {u : X → ℝ} (hu : Measurable u) :
    Measurable (fracInner μ s q u) := by
  have : TopologicalSpace.SeparableSpace X := separableSpace_of_isOpenPosMeasure μ
  by_cases hq : q = ⊤
  · subst hq
    let g : X × X → ℝ≥0∞ := fun p ↦ if dist p.1 p.2 = 0 then (0 : ℝ≥0∞) else
      ENNReal.ofReal (|u p.1 - u p.2| / dist p.1 p.2 ^ s)
    have hfun : fracInner μ s ⊤ u = fun x ↦ essSup (fun y ↦ g (x, y)) μ := by
      ext x; simp [fracInner_top, g]
    rw [hfun]
    refine measurable_essSup_prod μ (f := g) ?_
    have hdist : Measurable (fun p : X × X ↦ dist p.1 p.2) := continuous_dist.measurable
    have hcond : MeasurableSet {p : X × X | dist p.1 p.2 = 0} :=
      measurableSet_eq_fun hdist measurable_const
    refine Measurable.ite hcond measurable_const ?_
    have hnum : Measurable (fun p : X × X ↦ |u p.1 - u p.2|) :=
      continuous_abs.measurable.comp ((hu.comp measurable_fst).sub (hu.comp measurable_snd))
    exact (hnum.div (hdist.pow_const s)).ennreal_ofReal
  · have hfun : fracInner μ s q u = fun x ↦
        (∫⁻ y, Function.uncurry (fracKernel μ s q.toReal u) (x, y) ∂μ) ^ (1 / q.toReal) := by
      ext x; simp [fracInner_of_ne_top _ _ hq]
    rw [hfun]
    exact (measurable_fracKernel μ s q.toReal hu).lintegral_prod_right'.pow_const _

/-- Measurability of the outer fractional Sobolev integrand `x ↦ (fracInner μ s q u x) ^ p`. -/
theorem measurable_fracEnergyIntegrand (μ : Measure X) [IsFiniteMeasureOnBounded μ]
    [μ.IsOpenPosMeasure] (s p : ℝ) (q : ℝ≥0∞) {u : X → ℝ} (hu : Measurable u) :
    Measurable (fun x : X ↦ (fracInner μ s q u x) ^ p) :=
  (measurable_fracInner μ s q hu).pow_const p

end Measurability

/-! ### 3. Relative and Global Fractional Capacities -/

section Capacity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Admissibility predicate for relative fractional capacity `cap_{s,p,q}(E, Ω)`
(`Definition 2.1`): `u` is measurable, equals `1` on an open neighborhood of `E`, satisfies
`0 ≤ u x ≤ 1` on `Ω`, and vanishes outside `Ω`. -/
def IsCapAdmissible (E Ω : Set X) (u : X → ℝ) : Prop :=
  Measurable u ∧
    (∃ U : Set X, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, u x = 1) ∧
    (∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ 1) ∧
    (∀ x ∉ Ω, u x = 0)

theorem isCapAdmissible_def (E Ω : Set X) (u : X → ℝ) :
    IsCapAdmissible E Ω u = (Measurable u ∧
      (∃ U : Set X, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, u x = 1) ∧
      (∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x ∉ Ω, u x = 0)) := by
  unfold IsCapAdmissible; rfl

@[grind =]
theorem isCapAdmissible_iff {E Ω : Set X} {u : X → ℝ} :
    IsCapAdmissible E Ω u ↔ Measurable u ∧
      (∃ U : Set X, IsOpen U ∧ E ⊆ U ∧ ∀ x ∈ U, u x = 1) ∧
      (∀ x ∈ Ω, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ x ∉ Ω, u x = 0) := by
  unfold IsCapAdmissible; exact Iff.rfl

theorem IsCapAdmissible.measurable {E Ω : Set X} {u : X → ℝ} (h : IsCapAdmissible E Ω u) :
    Measurable u :=
  h.1

theorem IsCapAdmissible.eq_one_of_mem {E Ω : Set X} {u : X → ℝ} (h : IsCapAdmissible E Ω u)
    {x : X} (hx : x ∈ E) : u x = 1 := by
  rcases h.2.1 with ⟨U, _, hEU, hU⟩
  exact hU x (hEU hx)

theorem IsCapAdmissible.nonneg {E Ω : Set X} {u : X → ℝ} (h : IsCapAdmissible E Ω u) (x : X) :
    0 ≤ u x := by
  by_cases hx : x ∈ Ω
  · exact (h.2.2.1 x hx).1
  · rw [h.2.2.2 x hx]

theorem IsCapAdmissible.le_one {E Ω : Set X} {u : X → ℝ} (h : IsCapAdmissible E Ω u) (x : X) :
    u x ≤ 1 := by
  by_cases hx : x ∈ Ω
  · exact (h.2.2.1 x hx).2
  · rw [h.2.2.2 x hx]; exact zero_le_one

theorem IsCapAdmissible.zero_compl {E Ω : Set X} {u : X → ℝ} (h : IsCapAdmissible E Ω u)
    {x : X} (hx : x ∉ Ω) : u x = 0 :=
  h.2.2.2 x hx

theorem IsCapAdmissible.mono {E₁ E₂ Ω₁ Ω₂ : Set X} {u : X → ℝ} (hE : E₁ ⊆ E₂) (hΩ : Ω₂ ⊆ Ω₁)
    (hu : IsCapAdmissible E₂ Ω₂ u) : IsCapAdmissible E₁ Ω₁ u := by
  rcases hu with ⟨hm, ⟨U, hUo, hE₂U, hU1⟩, h01, hzero⟩
  refine ⟨hm, ⟨U, hUo, hE.trans hE₂U, hU1⟩, fun x _ ↦ ?_, fun x hx ↦ hzero x fun hx₂ ↦ hx (hΩ hx₂)⟩
  by_cases hx₂ : x ∈ Ω₂
  · exact h01 x hx₂
  · rw [hzero x hx₂]; exact ⟨le_rfl, zero_le_one⟩

/-- Convex combination of admissible functions preserves admissibility (`Theorem 3.8`). -/
theorem IsCapAdmissible.finset_sum {ι : Type*} (s : Finset ι) {E Ω : Set X} {a : ι → ℝ}
    {u : ι → X → ℝ} (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∑ i ∈ s, a i = 1)
    (hu : ∀ i ∈ s, IsCapAdmissible E Ω (u i)) :
    IsCapAdmissible E Ω (fun x ↦ ∑ i ∈ s, a i * u i x) := by
  classical
  let U : ι → Set X := fun i ↦ if hi : i ∈ s then (hu i hi).2.1.choose else univ
  have hUo : ∀ i ∈ s, IsOpen (U i) := fun i hi ↦ by
    simp only [U, hi, ↓reduceDIte]
    exact (hu i hi).2.1.choose_spec.1
  have hEU : ∀ i ∈ s, E ⊆ U i := fun i hi ↦ by
    simp only [U, hi, ↓reduceDIte]
    exact (hu i hi).2.1.choose_spec.2.1
  have hU1 : ∀ i ∈ s, ∀ x ∈ U i, u i x = 1 := fun i hi x hx ↦ by
    simp only [U, hi, ↓reduceDIte] at hx
    exact (hu i hi).2.1.choose_spec.2.2 x hx
  refine ⟨Finset.measurable_sum s fun i hi ↦ measurable_const.mul (hu i hi).measurable,
    ⟨⋂ i ∈ s, U i, s.finite_toSet.isOpen_biInter hUo, subset_iInter₂ hEU, fun x hx ↦ ?_⟩,
    fun x _ ↦ ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha0 i hi) ((hu i hi).nonneg x), ?_⟩,
    fun x hx ↦ Finset.sum_eq_zero fun i hi ↦ by rw [(hu i hi).zero_compl hx, mul_zero]⟩
  · simp only [mem_iInter] at hx
    calc ∑ i ∈ s, a i * u i x = ∑ i ∈ s, a i * 1 :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hU1 i hi x (hx i hi)]
      _ = 1 := by simpa using ha1
  · calc ∑ i ∈ s, a i * u i x ≤ ∑ i ∈ s, a i * 1 :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ((hu i hi).le_one x) (ha0 i hi)
      _ = 1 := by simpa using ha1

theorem isCapAdmissible_const_one (E : Set X) :
    IsCapAdmissible E (univ : Set X) (fun _ ↦ (1 : ℝ)) :=
  ⟨measurable_const, ⟨univ, isOpen_univ, subset_univ _, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ h ↦ absurd (mem_univ _) h⟩

theorem isCapAdmissible_indicator_of_isOpen [OpensMeasurableSpace X] {E Ω : Set X}
    (hE_open : IsOpen E) (hEΩ : E ⊆ Ω) :
    IsCapAdmissible E Ω (E.indicator fun _ ↦ (1 : ℝ)) :=
  ⟨measurable_const.indicator hE_open.measurableSet,
    ⟨E, hE_open, Subset.rfl, fun x hx ↦ indicator_of_mem hx _⟩,
    fun x _ ↦ by
      by_cases hx : x ∈ E
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx],
    fun x hx ↦ indicator_of_notMem (fun hxE ↦ hx (hEΩ hxE)) _⟩

/-- Relative fractional capacity `cap_{s,p,q}(E, Ω)` in `ℝ≥0∞` (`Definition 2.1`). -/
noncomputable def relCap [PseudoMetricSpace X] (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞)
    (E Ω : Set X) : ℝ≥0∞ :=
  ⨅ (u : X → ℝ) (_ : IsCapAdmissible E Ω u), fracEnergy μ s p q u

/-- Global bounded-support fractional capacity `cap_{s,p,q}(E, X)` (`Corollary 1.3(ii)`). -/
noncomputable def globalCap [PseudoMetricSpace X] (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞)
    (E : Set X) : ℝ≥0∞ :=
  ⨅ (u : X → ℝ) (_ : IsCapAdmissible E univ u ∧ ∃ S : Set X, Bornology.IsBounded S ∧
    ∀ x ∉ S, u x = 0), fracEnergy μ s p q u

theorem relCap_def [PseudoMetricSpace X] (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞)
    (E Ω : Set X) :
    relCap μ s p q E Ω = ⨅ (u : X → ℝ) (_ : IsCapAdmissible E Ω u), fracEnergy μ s p q u := by
  unfold relCap; rfl

theorem globalCap_def [PseudoMetricSpace X] (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞) (E : Set X) :
    globalCap μ s p q E =
      ⨅ (u : X → ℝ) (_ : IsCapAdmissible E univ u ∧ ∃ S : Set X, Bornology.IsBounded S ∧
        ∀ x ∉ S, u x = 0), fracEnergy μ s p q u := by
  unfold globalCap; rfl

theorem relCap_le_of_isCapAdmissible [PseudoMetricSpace X] {μ : Measure X} {s p : ℝ}
    {q : ℝ≥0∞} {E Ω : Set X} {u : X → ℝ} (hu : IsCapAdmissible E Ω u) :
    relCap μ s p q E Ω ≤ fracEnergy μ s p q u :=
  iInf₂_le u hu

theorem le_relCap [PseudoMetricSpace X] {μ : Measure X} {s p : ℝ} {q : ℝ≥0∞}
    {E Ω : Set X} {c : ℝ≥0∞} (hc : ∀ u, IsCapAdmissible E Ω u → c ≤ fracEnergy μ s p q u) :
    c ≤ relCap μ s p q E Ω :=
  le_iInf₂ hc

theorem relCap_mono [PseudoMetricSpace X] (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞)
    {E₁ E₂ Ω₁ Ω₂ : Set X} (hE : E₁ ⊆ E₂) (hΩ : Ω₂ ⊆ Ω₁) :
    relCap μ s p q E₁ Ω₁ ≤ relCap μ s p q E₂ Ω₂ :=
  le_relCap fun _ hu ↦ relCap_le_of_isCapAdmissible (hu.mono hE hΩ)

theorem globalCap_le_relCap [PseudoMetricSpace X] (μ : Measure X) (s p : ℝ) (q : ℝ≥0∞)
    {E Ω : Set X} (hΩ : Bornology.IsBounded Ω) :
    globalCap μ s p q E ≤ relCap μ s p q E Ω :=
  le_relCap fun u hu ↦
    iInf₂_le u ⟨hu.mono Subset.rfl (subset_univ Ω), Ω, hΩ, fun _ hx ↦ hu.zero_compl hx⟩

theorem relCap_eq_zero_of_univ [PseudoMetricSpace X] (μ : Measure X) (s : ℝ) {p : ℝ}
    (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (E : Set X) :
    relCap μ s p q E (univ : Set X) = 0 :=
  le_antisymm
    ((relCap_le_of_isCapAdmissible (isCapAdmissible_const_one E)).trans_eq
      (fracEnergy_const μ s hp hq 1))
    zero_le

end Capacity

/-! ### 4. Medians, Dyadic Conditions (D1)–(D2), and Annular Decay -/

section MedianDef

variable {X : Type*} [MeasurableSpace X]

/-- Median `m_u(E)` of `u : X → ℝ` over `E : Set X` (`main.tex:570`). -/
noncomputable def median (μ : Measure X) (u : X → ℝ) (E : Set X) : ℝ :=
  sInf {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2}

theorem median_def (μ : Measure X) (u : X → ℝ) (E : Set X) :
    median μ u E = sInf {M : ℝ | μ (E ∩ {x | M < u x}) < μ E / 2} := by
  unfold median; rfl

end MedianDef

section Structural

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Dyadic sum `D_{s,p,q}(μ, O)` from condition `(D1)` (`main.tex:328, 1020`). -/
noncomputable def dyadicSum (μ : Measure X) (O : X) (s p : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * p)) *
    (μ (ball O ((2 : ℝ) ^ (j + 1)))) ^ (oneSubDivQ p q)

theorem dyadicSum_def (μ : Measure X) (O : X) (s p : ℝ) (q : ℝ≥0∞) :
    dyadicSum μ O s p q = ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (j + 1)) ^ (-(s * p)) *
      (μ (ball O ((2 : ℝ) ^ (j + 1)))) ^ (oneSubDivQ p q) := by
  unfold dyadicSum; rfl

/-- Repaired dyadic tail condition `(D2)` (`main.tex:1111-1115`): for all `r > 0` and `j₀ : ℕ`
with `ENNReal.ofReal (2 ^ j₀ * r) ≤ ediam (univ : Set X)`, the dyadic tail over all `j ≥ j₀` with
`ENNReal.ofReal (2 ^ j * r) ≤ ediam (univ : Set X)` is bounded by `C_DT ≥ 1` times the
`j₀`-th term. -/
def HasDyadicTail (μ : Measure X) (O : X) (s p : ℝ) (q : ℝ≥0∞) (C_DT : ℝ) : Prop :=
  1 ≤ C_DT ∧ ∀ {r : ℝ} {j₀ : ℕ}, 0 < r →
    ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ≤ ediam (univ : Set X) →
    (∑' j : {j : ℕ // j₀ ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)},
      ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
        (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ p q)) ≤
      ENNReal.ofReal C_DT *
        (ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j₀ * r))) ^ (oneSubDivQ p q))

theorem hasDyadicTail_def (μ : Measure X) (O : X) (s p : ℝ) (q : ℝ≥0∞) (C_DT : ℝ) :
    HasDyadicTail μ O s p q C_DT = (1 ≤ C_DT ∧ ∀ {r : ℝ} {j₀ : ℕ}, 0 < r →
      ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ≤ ediam (univ : Set X) →
      (∑' j : {j : ℕ // j₀ ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)},
        ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ p q)) ≤
        ENNReal.ofReal C_DT *
          (ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ^ (-(s * p)) *
            (μ (ball O ((2 : ℝ) ^ j₀ * r))) ^ (oneSubDivQ p q))) := by
  unfold HasDyadicTail; rfl

@[grind =]
theorem hasDyadicTail_iff {μ : Measure X} {O : X} {s p : ℝ} {q : ℝ≥0∞} {C_DT : ℝ} :
    HasDyadicTail μ O s p q C_DT ↔ 1 ≤ C_DT ∧ ∀ {r : ℝ} {j₀ : ℕ}, 0 < r →
      ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ≤ ediam (univ : Set X) →
      (∑' j : {j : ℕ // j₀ ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)},
        ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ (oneSubDivQ p q)) ≤
        ENNReal.ofReal C_DT *
          (ENNReal.ofReal ((2 : ℝ) ^ j₀ * r) ^ (-(s * p)) *
            (μ (ball O ((2 : ℝ) ^ j₀ * r))) ^ (oneSubDivQ p q)) := by
  unfold HasDyadicTail; exact Iff.rfl

/-- Upper `η`-annular decay property centered at `O` (`main.tex:1688-1694`). -/
def HasUpperAnnularDecay (μ : Measure X) (O : X) (η c_A : ℝ) : Prop :=
  0 < η ∧ 1 ≤ c_A ∧ ∀ {r δ₁ δ₂ : ℝ}, 0 < r → 0 ≤ δ₁ → δ₁ ≤ δ₂ → δ₂ ≤ 1 →
    μ (ball O (r - δ₁ * r) \ ball O (r - δ₂ * r)) ≤
      ENNReal.ofReal (c_A * (δ₂ - δ₁) ^ η) * μ (ball O r)

theorem hasUpperAnnularDecay_def (μ : Measure X) (O : X) (η c_A : ℝ) :
    HasUpperAnnularDecay μ O η c_A = (0 < η ∧ 1 ≤ c_A ∧ ∀ {r δ₁ δ₂ : ℝ}, 0 < r → 0 ≤ δ₁ →
      δ₁ ≤ δ₂ → δ₂ ≤ 1 → μ (ball O (r - δ₁ * r) \ ball O (r - δ₂ * r)) ≤
        ENNReal.ofReal (c_A * (δ₂ - δ₁) ^ η) * μ (ball O r)) := by
  unfold HasUpperAnnularDecay; rfl

@[grind =]
theorem hasUpperAnnularDecay_iff {μ : Measure X} {O : X} {η c_A : ℝ} :
    HasUpperAnnularDecay μ O η c_A ↔ 0 < η ∧ 1 ≤ c_A ∧ ∀ {r δ₁ δ₂ : ℝ}, 0 < r → 0 ≤ δ₁ →
      δ₁ ≤ δ₂ → δ₂ ≤ 1 → μ (ball O (r - δ₁ * r) \ ball O (r - δ₂ * r)) ≤
        ENNReal.ofReal (c_A * (δ₂ - δ₁) ^ η) * μ (ball O r) := by
  unfold HasUpperAnnularDecay; exact Iff.rfl

/-- Repaired reverse `η`-annular decay property centered at `O` (`main.tex:1695`, restricted to
`0 ≤ δ₁ ≤ δ₂ ≤ 1 / 2` near `∂B_r` so it holds on `ℝⁿ` for all `n ≥ 1` with `η = 1`). -/
def HasReverseAnnularDecay (μ : Measure X) (O : X) (η c_A : ℝ) : Prop :=
  0 < η ∧ 1 ≤ c_A ∧ ∀ {r δ₁ δ₂ : ℝ}, 0 < r → 0 ≤ δ₁ → δ₁ ≤ δ₂ → δ₂ ≤ 1 / 2 →
    ENNReal.ofReal (c_A⁻¹ * (δ₂ - δ₁) ^ η) * μ (ball O r) ≤
      μ (ball O (r - δ₁ * r) \ ball O (r - δ₂ * r))

theorem hasReverseAnnularDecay_def (μ : Measure X) (O : X) (η c_A : ℝ) :
    HasReverseAnnularDecay μ O η c_A = (0 < η ∧ 1 ≤ c_A ∧ ∀ {r δ₁ δ₂ : ℝ}, 0 < r → 0 ≤ δ₁ →
      δ₁ ≤ δ₂ → δ₂ ≤ 1 / 2 → ENNReal.ofReal (c_A⁻¹ * (δ₂ - δ₁) ^ η) * μ (ball O r) ≤
        μ (ball O (r - δ₁ * r) \ ball O (r - δ₂ * r))) := by
  unfold HasReverseAnnularDecay; rfl

@[grind =]
theorem hasReverseAnnularDecay_iff {μ : Measure X} {O : X} {η c_A : ℝ} :
    HasReverseAnnularDecay μ O η c_A ↔ 0 < η ∧ 1 ≤ c_A ∧ ∀ {r δ₁ δ₂ : ℝ}, 0 < r → 0 ≤ δ₁ →
      δ₁ ≤ δ₂ → δ₂ ≤ 1 / 2 → ENNReal.ofReal (c_A⁻¹ * (δ₂ - δ₁) ^ η) * μ (ball O r) ≤
        μ (ball O (r - δ₁ * r) \ ball O (r - δ₂ * r)) := by
  unfold HasReverseAnnularDecay; exact Iff.rfl

/-- Outer-shell upper `η`-annular decay deduced from `HasUpperAnnularDecay` and doubling. -/
theorem HasUpperAnnularDecay.measure_ball_add_diff_le {μ : Measure X} {O : X} {η c_A : ℝ}
    (hA : HasUpperAnnularDecay μ O η c_A) {cD : ℝ≥0} (hD : IsDoublingMeasureWith cD μ)
    {r δ₁ δ₂ : ℝ} (hr : 0 < r) (h0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) :
    μ (ball O (r + δ₂ * r) \ ball O (r + δ₁ * r)) ≤
      ENNReal.ofReal (c_A * (δ₂ - δ₁) ^ η) * (cD : ℝ≥0∞) ^ 2 * μ (ball O r) := by
  let R : ℝ := r + δ₂ * r
  let d₁ : ℝ := 0
  let d₂ : ℝ := (δ₂ - δ₁) / (1 + δ₂)
  have hR : 0 < R := by dsimp [R]; nlinarith
  have hd12 : d₁ ≤ d₂ := div_nonneg (sub_nonneg.mpr h12) (by linarith)
  have hd2 : d₂ ≤ 1 := by
    dsimp [d₂]; rw [div_le_one (by linarith)]; linarith
  have hR1 : R - d₁ * R = r + δ₂ * r := by dsimp [R, d₁]; ring
  have hR2 : R - d₂ * R = r + δ₁ * r := by
    dsimp [R, d₂]
    have hpos : 1 + δ₂ ≠ 0 := by linarith
    field_simp [hpos]
    ring
  have hdiff := hA.2.2 hR (le_rfl : 0 ≤ d₁) hd12 hd2
  rw [hR1, hR2] at hdiff
  have hpow : (d₂ - d₁) ^ η ≤ (δ₂ - δ₁) ^ η := by
    refine Real.rpow_le_rpow (by dsimp [d₁, d₂]; positivity) ?_ hA.1.le
    dsimp [d₁, d₂]; rw [sub_zero]; exact div_le_self (sub_nonneg.mpr h12) (by linarith)
  have hcoeff : ENNReal.ofReal (c_A * (d₂ - d₁) ^ η) ≤ ENNReal.ofReal (c_A * (δ₂ - δ₁) ^ η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hA.2.1))
  have hball : μ (ball O R) ≤ (cD : ℝ≥0∞) ^ 2 * μ (ball O r) :=
    (measure_mono (ball_subset_ball (by dsimp [R]; nlinarith))).trans
      (hD.measure_ball_two_mul_le O hr)
  calc μ (ball O (r + δ₂ * r) \ ball O (r + δ₁ * r))
    _ ≤ ENNReal.ofReal (c_A * (d₂ - d₁) ^ η) * μ (ball O R) := hdiff
    _ ≤ ENNReal.ofReal (c_A * (δ₂ - δ₁) ^ η) * ((cD : ℝ≥0∞) ^ 2 * μ (ball O r)) :=
      mul_le_mul hcoeff hball zero_le zero_le
    _ = ENNReal.ofReal (c_A * (δ₂ - δ₁) ^ η) * (cD : ℝ≥0∞) ^ 2 * μ (ball O r) := by
      rw [mul_assoc]

/-- Outer-shell reverse `η`-annular decay deduced from `HasReverseAnnularDecay`. -/
theorem HasReverseAnnularDecay.measure_ball_add_diff_ge {μ : Measure X} {O : X} {η c_A : ℝ}
    (hA : HasReverseAnnularDecay μ O η c_A) {r δ₁ δ₂ : ℝ} (hr : 0 < r) (h0 : 0 ≤ δ₁)
    (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) :
    ENNReal.ofReal (c_A⁻¹ * 2 ^ (-η) * (δ₂ - δ₁) ^ η) * μ (ball O r) ≤
      μ (ball O (r + δ₂ * r) \ ball O (r + δ₁ * r)) := by
  let R : ℝ := r + δ₂ * r
  let d₁ : ℝ := 0
  let d₂ : ℝ := (δ₂ - δ₁) / (1 + δ₂)
  have hR : 0 < R := by dsimp [R]; nlinarith
  have hd12 : d₁ ≤ d₂ := div_nonneg (sub_nonneg.mpr h12) (by linarith)
  have hd2 : d₂ ≤ 1 / 2 := by
    dsimp [d₂]; rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  have hR1 : R - d₁ * R = r + δ₂ * r := by dsimp [R, d₁]; ring
  have hR2 : R - d₂ * R = r + δ₁ * r := by
    dsimp [R, d₂]
    have hpos : 1 + δ₂ ≠ 0 := by linarith
    field_simp [hpos]
    ring
  have hdiff := hA.2.2 hR (le_rfl : 0 ≤ d₁) hd12 hd2
  rw [hR1, hR2] at hdiff
  have hpow : 2 ^ (-η) * (δ₂ - δ₁) ^ η ≤ (d₂ - d₁) ^ η := by
    rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two,
      ← Real.mul_rpow (by positivity) (sub_nonneg.mpr h12)]
    refine Real.rpow_le_rpow (by positivity) ?_ hA.1.le
    dsimp [d₁, d₂]; rw [sub_zero, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr h12) (by linarith) (by linarith)
  have hcoeff : ENNReal.ofReal (c_A⁻¹ * 2 ^ (-η) * (δ₂ - δ₁) ^ η) ≤
      ENNReal.ofReal (c_A⁻¹ * (d₂ - d₁) ^ η) := by
    rw [mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow
      (inv_nonneg.mpr (zero_le_one.trans hA.2.1)))
  have hball : μ (ball O r) ≤ μ (ball O R) :=
    measure_mono (ball_subset_ball (by dsimp [R]; nlinarith))
  calc ENNReal.ofReal (c_A⁻¹ * 2 ^ (-η) * (δ₂ - δ₁) ^ η) * μ (ball O r)
    _ ≤ ENNReal.ofReal (c_A⁻¹ * (d₂ - d₁) ^ η) * μ (ball O R) :=
      mul_le_mul hcoeff hball zero_le zero_le
    _ ≤ μ (ball O (r + δ₂ * r) \ ball O (r + δ₁ * r)) := hdiff

/-! ### 5. Open-Ball Doubling Helpers -/

/-- Dyadic open-ball doubling: `μ (ball x (2 ^ k * r)) ≤ cD ^ (2 * k) * μ (ball x r)` for
`k : ℕ` and `0 < r`. -/
theorem measure_ball_two_pow_mul_le {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (ball x ((2 : ℝ) ^ k * r)) ≤ (cD : ℝ≥0∞) ^ (2 * k) * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (ball x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (ball x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ (cD : ℝ≥0∞) ^ 2 * μ (ball x ((2 : ℝ) ^ k * r)) :=
        hD.measure_ball_two_mul_le x (by positivity)
      _ ≤ (cD : ℝ≥0∞) ^ 2 * ((cD : ℝ≥0∞) ^ (2 * k) * μ (ball x r)) := mul_le_mul_right ih _
      _ = (cD : ℝ≥0∞) ^ (2 * (k + 1)) * μ (ball x r) := by
        rw [← mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]

/-- Open-ball doubling across any fixed factor `t : ℝ`: there exists `k : ℕ` such that
`μ (ball x (t * r)) ≤ cD ^ (2 * k) * μ (ball x r)` for all `x` and `r > 0`. -/
theorem measure_ball_mul_le_of_pos {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ)
    (t : ℝ) : ∃ k : ℕ, ∀ (x : X) {r : ℝ}, 0 < r →
      μ (ball x (t * r)) ≤ (cD : ℝ≥0∞) ^ (2 * k) * μ (ball x r) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t one_lt_two
  refine ⟨k, fun x {r} hr ↦ ?_⟩
  exact (measure_mono (ball_subset_ball (mul_le_mul_of_nonneg_right hk.le hr.le))).trans
    (measure_ball_two_pow_mul_le hD k x hr)

end Structural

end Papers.arxiv_2610_24752

end
