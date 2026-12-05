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

public import Papers.arxiv_2610_24752.Defs
public import Papers.arxiv_2610_24752.Prelims
public import Papers.arxiv_2610_24752.FatAnnuliCombHardy

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Dyadic Annuli Partition, Measurability, and Reverse-Doubling Helpers

Sets up restricted inner functionals `fracInnerOn`, dyadic balls/annuli `dBall`/`dAnn`/`lowerBall`/
`diagSet`/`upperSet`, Borel measurability under `OpensMeasurableSpace`, dyadic tail and
reverse-doubling Hölder helpers for `Theorem 3.8` (`thm0_1.9`, `main.tex:1346-1359`) under
standard Lean axioms.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_24752

section DyadicSetup

/-- Restricted inner fractional `L^q` functional on `E : Set X`. -/
noncomputable def fracInnerOn {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) (q : ℝ≥0∞) (u : X → ℝ) (E : Set X) (x : X) : ℝ≥0∞ :=
  if q = ⊤ then essSup (E.indicator fun y ↦ if dist x y = 0 then 0 else
      ENNReal.ofReal (|u x - u y| / dist x y ^ s)) μ
  else (∫⁻ y in E, fracKernel μ s q.toReal u x y ∂μ) ^ (1 / q.toReal)

theorem fracInnerOn_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) (u : X → ℝ) (E : Set X) (x : X) :
    fracInnerOn μ s ⊤ u E x = essSup (E.indicator fun y ↦ if dist x y = 0 then 0 else
      ENNReal.ofReal (|u x - u y| / dist x y ^ s)) μ := by
  unfold fracInnerOn; simp

theorem fracInnerOn_of_ne_top {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ ⊤) (u : X → ℝ) (E : Set X) (x : X) :
    fracInnerOn μ s q u E x = (∫⁻ y in E, fracKernel μ s q.toReal u x y ∂μ) ^ (1 / q.toReal) := by
  unfold fracInnerOn; simp [hq]

theorem fracInnerOn_univ {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) (q : ℝ≥0∞) (u : X → ℝ) (x : X) :
    fracInnerOn μ s q u univ x = fracInner μ s q u x := by
  by_cases hq : q = ⊤
  · subst hq; rw [fracInnerOn_top, fracInner_top, indicator_univ]
  · rw [fracInnerOn_of_ne_top _ _ hq, fracInner_of_ne_top _ _ hq, Measure.restrict_univ]

theorem essSup_indicator_rpow_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {s p : ℝ} (hp : 0 < p) {u : X → ℝ} {E : Set X} {x : X} {B : ℝ}
    (hB : 0 ≤ B) (hker : ∀ y ∈ E, dist x y ≠ 0 → |u x - u y| / dist x y ^ s ≤ B) :
    (fracInnerOn μ s ⊤ u E x) ^ p ≤ ENNReal.ofReal (B ^ p) := by
  have hess : fracInnerOn μ s ⊤ u E x ≤ ENNReal.ofReal B := by
    rw [fracInnerOn_top]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]; split_ifs with hd
      · exact zero_le
      · exact ENNReal.ofReal_le_ofReal (hker y hy hd)
    · simp [indicator_of_notMem hy]
  exact (ENNReal.rpow_le_rpow hess hp.le).trans_eq (ENNReal.ofReal_rpow_of_nonneg hB hp.le)

theorem measurable_measure_ball_prod_opens {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] :
    Measurable (fun p : X × ℝ ↦ μ (ball p.1 p.2)) := by
  have := separableSpace_of_isOpenPosMeasure μ
  have := UniformSpace.secondCountable_of_separable X
  refine measurable_of_Ioi fun c ↦ IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro ⟨x, r⟩ hmem; change c < μ (ball x r) at hmem
  have hcov : ball x r = ⋃ k : ℕ, ball x (r - 1 / ((k : ℝ) + 1)) := by
    ext z; simp only [mem_ball, mem_iUnion]
    exact ⟨fun hz ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz); ⟨k, by linarith⟩,
      fun ⟨k, hk⟩ ↦ by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := (by positivity); linarith⟩
  have hmono : Monotone (fun k : ℕ ↦ ball x (r - 1 / ((k : ℝ) + 1))) := fun _ _ hab ↦
    ball_subset_ball (sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hab)) r)
  rw [hcov, hmono.measure_iUnion] at hmem; obtain ⟨k, hk⟩ := lt_iSup_iff.mp hmem
  set δ : ℝ := 1 / ((k : ℝ) + 1); have hδ : 0 < δ := by positivity
  refine ⟨ball x (δ / 2) ×ˢ ball r (δ / 2), fun p hp ↦ hk.trans_le (measure_mono fun z hz ↦ ?_),
    isOpen_ball.prod isOpen_ball, mem_ball_self (half_pos hδ), mem_ball_self (half_pos hδ)⟩
  rw [mem_ball] at hz ⊢
  linarith [dist_triangle z x p.1, dist_comm x p.1,
    (abs_lt.mp (by simpa [Real.dist_eq] using hp.2 : |p.2 - r| < δ / 2)).1,
    show dist p.1 x < δ / 2 from hp.1]

theorem measurable_fracKernel_opens {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (s q : ℝ) {u : X → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry (fracKernel μ s q u)) := by
  have := separableSpace_of_isOpenPosMeasure μ
  have := UniformSpace.secondCountable_of_separable X
  have hd : Measurable (fun p : X × X ↦ dist p.1 p.2) := continuous_dist.measurable
  have hux : Measurable (fun p : X × X ↦ u p.1) := hu.comp measurable_fst
  have huy : Measurable (fun p : X × X ↦ u p.2) := hu.comp measurable_snd
  rw [show Function.uncurry (fracKernel μ s q u) = fun p : X × X ↦
      if dist p.1 p.2 = 0 ∨ u p.1 = u p.2 then 0 else ENNReal.ofReal (|u p.1 - u p.2| ^ q) /
        (ENNReal.ofReal (dist p.1 p.2 ^ (s * q)) * μ (ball p.1 (dist p.1 p.2))) by
    ext ⟨x, y⟩; simp [fracKernel_def]]
  exact Measurable.ite ((measurableSet_eq_fun hd measurable_const).union
      (measurableSet_eq_fun hux huy)) measurable_const
    ((((continuous_abs.measurable.comp (hux.sub huy)).pow_const q).ennreal_ofReal).div
      (((hd.pow_const (s * q)).ennreal_ofReal).mul
        ((measurable_measure_ball_prod_opens μ).comp (measurable_fst.prodMk hd))))

theorem measurable_fracInnerOn_opens {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (s : ℝ) (q : ℝ≥0∞) {u : X → ℝ} (hu : Measurable u) {S : Set X} (hS : MeasurableSet S) :
    Measurable (fracInnerOn μ s q u S) := by
  have := separableSpace_of_isOpenPosMeasure μ
  have := UniformSpace.secondCountable_of_separable X
  by_cases hq : q = ⊤
  · subst hq; classical
    let g : X × X → ℝ≥0∞ := fun p ↦ if p.2 ∈ S then
      (if dist p.1 p.2 = 0 then 0 else ENNReal.ofReal (|u p.1 - u p.2| / dist p.1 p.2 ^ s)) else 0
    rw [show fracInnerOn μ s ⊤ u S = fun x ↦ essSup (fun y ↦ g (x, y)) μ by
      ext x; simp only [fracInnerOn_top, g]; rfl]
    refine measurable_essSup_prod μ (f := g) ?_
    have hd : Measurable (fun p : X × X ↦ dist p.1 p.2) := continuous_dist.measurable
    exact Measurable.ite (measurable_snd hS) (Measurable.ite (measurableSet_eq_fun hd
      measurable_const) measurable_const (((continuous_abs.measurable.comp
      ((hu.comp measurable_fst).sub (hu.comp measurable_snd))).div
      (hd.pow_const s)).ennreal_ofReal)) measurable_const
  · rw [show fracInnerOn μ s q u S = fun x ↦
        (∫⁻ y, Function.uncurry (fracKernel μ s q.toReal u) (x, y) ∂(μ.restrict S)) ^
          (1 / q.toReal) by ext x; rw [fracInnerOn_of_ne_top _ _ hq]; rfl]
    exact (measurable_fracKernel_opens μ s q.toReal hu).lintegral_prod_right'.pow_const _

theorem setLIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (t : Finset ι) (E : ι → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ a in ⋃ i ∈ t, E i, f a ∂μ ≤ ∑ i ∈ t, ∫⁻ a in E i, f a ∂μ :=
  (lintegral_mono' (Measure.restrict_biUnion_le t.countable_toSet) le_rfl).trans_eq (by
    rw [lintegral_sum_measure f _, tsum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach t fun i ↦ ∫⁻ a in E i, f a ∂μ)

theorem fracInnerOn_rpow_add_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (s : ℝ) {p : ℝ} (hp : 0 < p) {q : ℝ≥0∞} (hq : 0 < q) (u : X → ℝ)
    {A B S : Set X} (hS : S ⊆ A ∪ B) (x : X) :
    (fracInnerOn μ s q u S x) ^ p ≤
      ENNReal.ofReal ((2 : ℝ) ^ (if q = ⊤ then p else max p (p / q.toReal))) *
        ((fracInnerOn μ s q u A x) ^ p + (fracInnerOn μ s q u B x) ^ p) := by
  by_cases htop : q = ⊤
  · subst htop; simp only [fracInnerOn_top, ↓reduceIte]
    let f : X → ℝ≥0∞ := fun y ↦ if dist x y = 0 then 0 else
      ENNReal.ofReal (|u x - u y| / dist x y ^ s)
    have hae : ∀ᵐ y ∂μ,
        S.indicator f y ≤ essSup (A.indicator f) μ + essSup (B.indicator f) μ := by
      filter_upwards [ae_le_essSup (μ := μ) (f := A.indicator f),
        ae_le_essSup (μ := μ) (f := B.indicator f)] with y hyA hyB
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        rcases hS hy with hA | hB
        · exact ((indicator_of_mem hA f).symm.trans_le hyA).trans le_self_add
        · exact ((indicator_of_mem hB f).symm.trans_le hyB).trans le_add_self
      · simp [indicator_of_notMem hy]
    exact (ENNReal.rpow_le_rpow (essSup_le_of_ae_le _ hae) hp.le).trans
      (ennreal_rpow_add_le_two_rpow hp _ _)
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' htop
    have hint : ∫⁻ y in S, fracKernel μ s q.toReal u x y ∂μ ≤
        ∫⁻ y in A, fracKernel μ s q.toReal u x y ∂μ +
          ∫⁻ y in B, fracKernel μ s q.toReal u x y ∂μ :=
      (lintegral_mono_set hS).trans ((lintegral_mono' (Measure.restrict_union_le A B)
        le_rfl).trans_eq (lintegral_add_measure _ _ _))
    simp only [fracInnerOn_of_ne_top _ _ htop, htop, ↓reduceIte]
    have hpow := ENNReal.rpow_le_rpow hint (div_pos hp hqr).le
    simp only [← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow ⊢
    exact hpow.trans ((ennreal_rpow_add_le_two_rpow (div_pos hp hqr) _ _).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (le_max_right p (p / q.toReal)))) _))

/-- Dyadic ball `ball O (2 ^ j * r)`. -/
noncomputable def dBall {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (j : ℕ) :
    Set X := ball O ((2 : ℝ) ^ j * r)

theorem dBall_def {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (j : ℕ) :
    dBall O r j = ball O ((2 : ℝ) ^ j * r) := by
  unfold dBall; rfl

/-- Dyadic annulus `dBall O r j \ dBall O r (j - 1)` (`ball O r` at `j = 0`). -/
noncomputable def dAnn {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) : ℕ → Set X
  | 0 => ball O r
  | j + 1 => dBall O r (j + 1) \ dBall O r j

@[simp]
theorem dAnn_zero {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) :
    dAnn O r 0 = ball O r := by
  unfold dAnn; rfl

@[simp]
theorem dAnn_succ {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (j : ℕ) :
    dAnn O r (j + 1) = dBall O r (j + 1) \ dBall O r j := by
  unfold dAnn; rfl

/-- Lower dyadic region `dBall O r (i - 2)` when `2 ≤ i`, and `∅` otherwise. -/
noncomputable def lowerBall {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (i : ℕ) :
    Set X := if 2 ≤ i then dBall O r (i - 2) else ∅

theorem lowerBall_def {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (i : ℕ) :
    lowerBall O r i = if 2 ≤ i then dBall O r (i - 2) else ∅ := by
  unfold lowerBall; rfl

/-- Diagonal band of dyadic annuli adjacent to `i`. -/
noncomputable def diagSet {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ)
    (i₀ i : ℕ) : Set X :=
  if i < i₀ then ⋃ j ∈ Finset.Icc (i - 1) (i + 1), dAnn O r j else (lowerBall O r i₀)ᶜ

theorem diagSet_def {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (i₀ i : ℕ) :
    diagSet O r i₀ i =
      if i < i₀ then ⋃ j ∈ Finset.Icc (i - 1) (i + 1), dAnn O r j else (lowerBall O r i₀)ᶜ := by
  unfold diagSet; rfl

/-- Upper dyadic region `(dBall O r (i + 1))ᶜ`. -/
noncomputable def upperSet {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (i : ℕ) :
    Set X := (dBall O r (i + 1))ᶜ

theorem upperSet_def {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (i : ℕ) :
    upperSet O r i = (dBall O r (i + 1))ᶜ := by
  unfold upperSet; rfl

theorem dBall_measurableSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (O : X) (r : ℝ) (j : ℕ) : MeasurableSet (dBall O r j) := by
  rw [dBall_def]; exact measurableSet_ball

theorem dAnn_measurableSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (O : X) (r : ℝ) (j : ℕ) : MeasurableSet (dAnn O r j) := by
  cases j
  · rw [dAnn_zero]; exact measurableSet_ball
  · rw [dAnn_succ]; exact (dBall_measurableSet O r _).diff (dBall_measurableSet O r _)

theorem lowerBall_measurableSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (O : X) (r : ℝ) (i : ℕ) : MeasurableSet (lowerBall O r i) := by
  rw [lowerBall_def]; split_ifs
  · exact dBall_measurableSet O r _
  · exact MeasurableSet.empty

theorem diagSet_measurableSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (O : X) (r : ℝ) (i₀ i : ℕ) : MeasurableSet (diagSet O r i₀ i) := by
  rw [diagSet_def]; split_ifs
  · exact Finset.measurableSet_biUnion _ fun _ _ ↦ dAnn_measurableSet O r _
  · exact (lowerBall_measurableSet O r i₀).compl

theorem upperSet_measurableSet {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (O : X) (r : ℝ) (i : ℕ) : MeasurableSet (upperSet O r i) := by
  rw [upperSet_def]; exact (dBall_measurableSet O r _).compl

theorem dAnn_subset_dBall {X : Type*} [PseudoMetricSpace X] (O : X) (r : ℝ) (j : ℕ) :
    dAnn O r j ⊆ dBall O r j := by
  cases j
  · simp [dAnn_zero, dBall_def]
  · rw [dAnn_succ]; exact sdiff_subset

theorem dBall_subset_dBall_of_le {X : Type*} [PseudoMetricSpace X] (O : X) {r : ℝ}
    (hr : 0 < r) {a b : ℕ} (hab : a ≤ b) : dBall O r a ⊆ dBall O r b := by
  rw [dBall_def, dBall_def]
  exact ball_subset_ball (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hab) hr.le)

theorem dBall_eq_biUnion_dAnn {X : Type*} [PseudoMetricSpace X] (O : X) {r : ℝ}
    (hr : 0 < r) (n : ℕ) : dBall O r n = ⋃ j ∈ Finset.range (n + 1), dAnn O r j := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · classical
    have hex : ∃ m : ℕ, x ∈ dBall O r m := ⟨n, hx⟩; let m := Nat.find hex
    refine mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (by have := Nat.find_min' hex hx; omega), ?_⟩
    cases hm : m with
    | zero =>
      have h := Nat.find_spec hex; change x ∈ dBall O r m at h; rw [hm] at h
      simpa [dAnn_zero, dBall_def] using h
    | succ k =>
      have h := Nat.find_spec hex; change x ∈ dBall O r m at h; rw [hm] at h
      exact ⟨h, Nat.find_min hex (by change k < m; omega)⟩
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    exact dBall_subset_dBall_of_le O hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (dAnn_subset_dBall O r j hxj)

theorem measure_dAnn_eq_ofReal {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnBounded μ] (O : X) (r : ℝ) (j : ℕ) :
    μ (dAnn O r j) = ENNReal.ofReal (μ.real (dAnn O r j)) := by
  have hfin : μ (dBall O r j) ≠ ∞ := by rw [dBall_def]; exact measure_ball_ne_top_of_bounded
  rw [measureReal_def, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top hfin (measure_mono (dAnn_subset_dBall O r j)))]

theorem measure_dBall_eq_ofReal {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasureOnBounded μ] (O : X) (r : ℝ) (j : ℕ) :
    μ (dBall O r j) = ENNReal.ofReal (μ.real (dBall O r j)) := by
  rw [dBall_def, measureReal_def, ENNReal.ofReal_toReal measure_ball_ne_top_of_bounded]

theorem measureReal_dAnn_le_two_pow_mul_dBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnBounded μ] (O : X) {σ cσ : ℝ}
    (hcσ : 0 < cσ)
    (hRD_b : ∀ x : X, ∀ {r r₀ : ℝ}, 0 < r → r < r₀ → ENNReal.ofReal r₀ < ediam (univ : Set X) →
      μ (ball x r) ≤ ENNReal.ofReal (cσ * (r / r₀) ^ σ) * μ (ball x r₀))
    {r : ℝ} (hr : 0 < r) {j k i₀ : ℕ} (hjk : j ≤ k) (hki₀ : k ≤ i₀)
    (hdiam : ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X)) :
    μ.real (dAnn O r j) ≤ max cσ 1 * (2 : ℝ) ^ (-((k - j : ℕ) : ℝ) * σ) *
      μ.real (dBall O r k) := by
  have hfin : μ (dBall O r k) ≠ ∞ := by rw [dBall_def]; exact measure_ball_ne_top_of_bounded
  have hsub : μ.real (dAnn O r j) ≤ μ.real (dBall O r j) :=
    measureReal_mono (dAnn_subset_dBall O r j) (ne_top_of_le_ne_top hfin
      (measure_mono (dBall_subset_dBall_of_le O hr hjk)))
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · simpa using hsub.trans (le_mul_of_one_le_left measureReal_nonneg (le_max_right cσ 1))
  · have hdiam_k : ENNReal.ofReal ((2 : ℝ) ^ k * r) < ediam (univ : Set X) :=
      (ENNReal.ofReal_le_ofReal (by
        have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hki₀) hr.le
        linarith [show (0 : ℝ) < (2 : ℝ) ^ i₀ * r by positivity])).trans_lt hdiam
    have hrb := hRD_b O (by positivity : 0 < (2 : ℝ) ^ j * r)
      (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_two hlt) hr) hdiam_k
    have hquo : ((2 : ℝ) ^ j * r) / ((2 : ℝ) ^ k * r) = (2 : ℝ) ^ (-((k - j : ℕ) : ℝ)) := by
      rw [mul_div_mul_right _ _ hr.ne', ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_sub zero_lt_two, Nat.cast_sub hjk, neg_sub]
    rw [hquo, ← Real.rpow_mul zero_le_two, ← dBall_def O r j, ← dBall_def O r k,
      measure_dBall_eq_ofReal μ O r j, measure_dBall_eq_ofReal μ O r k,
      ← ENNReal.ofReal_mul (by positivity)] at hrb
    exact hsub.trans (((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left cσ 1) (by positivity))
        measureReal_nonneg))

theorem setLIntegral_compl_dBall_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} (O : X) {r : ℝ} (hr : 0 < r) (i₀ : ℕ) (f : X → ℝ≥0∞)
    {C : ℝ≥0∞} {g : ℕ → ℝ≥0∞}
    (hm : ∀ m : {m : ℕ // i₀ ≤ m ∧ ENNReal.ofReal ((2 : ℝ) ^ m * r) ≤ ediam (univ : Set X)},
      ∫⁻ x in dBall O r (m.1 + 1) \ dBall O r m.1, f x ∂μ ≤ C * g m.1) :
    ∫⁻ x in (dBall O r i₀)ᶜ, f x ∂μ ≤
      C * ∑' m : {m : ℕ // i₀ ≤ m ∧ ENNReal.ofReal ((2 : ℝ) ^ m * r) ≤ ediam (univ : Set X)},
        g m.1 := by
  let Sidx := {m : ℕ // i₀ ≤ m ∧ ENNReal.ofReal ((2 : ℝ) ^ m * r) ≤ ediam (univ : Set X)}
  have hcov : (dBall O r i₀)ᶜ ⊆ ⋃ m : Sidx, dBall O r (m.1 + 1) \ dBall O r m.1 := fun y hy ↦ by
    have hy_lb : (2 : ℝ) ^ i₀ * r ≤ dist O y := by
      simpa [dBall_def, mem_ball, dist_comm] using hy
    have hex : ∃ k : ℕ, dist O y < (2 : ℝ) ^ k * r :=
      let ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist O y / r) one_lt_two; ⟨k, (div_lt_iff₀ hr).mp hk⟩
    classical
    let k := Nat.find hex
    have hk_gt : i₀ < k := by
      by_contra! hle
      exact absurd (lt_of_le_of_lt hy_lb ((Nat.find_spec hex).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hle) hr.le))) (lt_irrefl _)
    have hm_lb : (2 : ℝ) ^ (k - 1) * r ≤ dist O y :=
      not_lt.mp (Nat.find_min hex (by omega : k - 1 < k))
    refine mem_iUnion.mpr ⟨⟨k - 1, by omega, (ENNReal.ofReal_le_ofReal hm_lb).trans
      ((edist_dist O y).symm.trans_le (Metric.edist_le_ediam_of_mem (mem_univ O) (mem_univ y)))⟩,
      ?_⟩
    simpa [dBall_def, show k - 1 + 1 = k by omega, mem_ball, dist_comm] using
      ⟨Nat.find_spec hex, hm_lb⟩
  exact ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)).trans
    ((tsum_le_tsum fun m ↦ hm m).trans_eq ENNReal.tsum_mul_left)

theorem setLIntegral_fracKernel_ann_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {cD : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith cD μ) (hcD : 1 ≤ cD)
    {O x : X} {s qR R R' B : ℝ} (hs : 0 < s) (hq : 0 < qR) (hR' : 0 < R')
    {u : X → ℝ} {S : Set X} (hS : MeasurableSet S)
    (hx8 : dist O x + R ≤ 8 * R') (hpt : ∀ y ∈ S, R' ≤ dist x y ∧ |u x - u y| ≤ B) :
    ∫⁻ y in S, fracKernel μ s qR u x y ∂μ ≤
      (cD : ℝ≥0∞) ^ 6 * ENNReal.ofReal (R' ^ (-(s * qR)) * B ^ qR) *
        (μ S * (μ (ball O R))⁻¹) := by
  have hsub : ball O R ⊆ ball x ((2 : ℝ) ^ 3 * R') := fun z hz ↦ by
    rw [mem_ball] at hz ⊢; linarith [dist_triangle z O x, show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hcD6_0 : (cD : ℝ≥0∞) ^ 6 ≠ 0 :=
    pow_ne_zero 6 (by exact_mod_cast (zero_lt_one.trans_le hcD).ne')
  have hker : ∀ y ∈ S, fracKernel μ s qR u x y ≤
      (cD : ℝ≥0∞) ^ 6 * ENNReal.ofReal (R' ^ (-(s * qR)) * B ^ qR) * (μ (ball O R))⁻¹ := by
    intro y hy; obtain ⟨hxy, hu_le⟩ := hpt y hy
    have hinv_μ : (μ (ball x (dist x y)))⁻¹ ≤ (cD : ℝ≥0∞) ^ 6 * (μ (ball O R))⁻¹ := by
      have hinv := ENNReal.inv_le_inv.mpr ((measure_mono hsub).trans
        ((measure_ball_two_pow_mul_le hD 3 x hR').trans
          (mul_le_mul_right (measure_mono (ball_subset_ball hxy)) _)))
      rw [ENNReal.mul_inv (Or.inl hcD6_0) (Or.inl (ENNReal.pow_ne_top ENNReal.coe_ne_top))] at hinv
      calc _ = (cD : ℝ≥0∞) ^ 6 * (((cD : ℝ≥0∞) ^ 6)⁻¹ * (μ (ball x (dist x y)))⁻¹) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hcD6_0 (ENNReal.pow_ne_top ENNReal.coe_ne_top),
              one_mul]
        _ ≤ _ := mul_le_mul_right hinv _
    have hdist_inv : (ENNReal.ofReal (dist x y ^ (s * qR)))⁻¹ ≤
        ENNReal.ofReal (R' ^ (-(s * qR))) :=
      (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow hR'.le hxy (mul_pos hs hq).le))).trans_eq (by
          rw [Real.rpow_neg hR'.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR' _)])
    have hdx_pos : 0 < dist x y := hR'.trans_le hxy
    rw [fracKernel_of_dist_pos hq hdx_pos, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hdx_pos _)).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
    refine (mul_le_mul (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hu_le hq.le))
      (mul_le_mul hdist_inv hinv_μ zero_le zero_le) zero_le zero_le).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR'.le _)]; ring
  exact (setLIntegral_mono' hS hker).trans_eq (by rw [setLIntegral_const]; ring)

theorem hasDyadicTail_Icc_real_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure] {O : X} {s p : ℝ}
    {q : ℝ≥0∞} {C_DT : ℝ} (hDT : HasDyadicTail μ O s p q C_DT) {r : ℝ} (hr : 0 < r)
    {i₀ k : ℕ} (hk : k ≤ i₀)
    (hdiam : ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X)) :
    ∑ i ∈ Finset.Icc k i₀, ((2 : ℝ) ^ i * r) ^ (-(s * p)) *
        μ.real (dBall O r i) ^ (oneSubDivQ p q) ≤
      C_DT * (((2 : ℝ) ^ k * r) ^ (-(s * p)) * μ.real (dBall O r k) ^ (oneSubDivQ p q)) := by
  let Sidx := {j : ℕ // k ≤ j ∧ ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)}
  have hdiam_j : ∀ j ≤ i₀, ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X) := fun j hj ↦
    (ENNReal.ofReal_le_ofReal (by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hr.le
      linarith [show (0 : ℝ) < (2 : ℝ) ^ i₀ * r by positivity])).trans hdiam.le
  let f : Finset.Icc k i₀ → Sidx := fun i ↦
    ⟨i.1, (Finset.mem_Icc.mp i.2).1, hdiam_j i.1 (Finset.mem_Icc.mp i.2).2⟩
  have hterm : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ j * r) ^ (-(s * p)) *
      (μ (ball O ((2 : ℝ) ^ j * r))) ^ oneSubDivQ p q =
      ENNReal.ofReal (((2 : ℝ) ^ j * r) ^ (-(s * p)) *
        μ.real (dBall O r j) ^ oneSubDivQ p q) := fun j ↦ by
    rw [dBall_def]
    conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ball_ne_top_of_bounded (μ := μ)
      (x := O) (r := (2 : ℝ) ^ j * r))]
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← measureReal_def,
      ENNReal.ofReal_rpow_of_pos (measureReal_ball_pos μ O (by positivity)),
      ← ENNReal.ofReal_mul (by positivity)]
  have hCDT0 : 0 ≤ C_DT := zero_le_one.trans (hasDyadicTail_iff.mp hDT).1
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCDT0 (by positivity))).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_attach (Finset.Icc k i₀)]
  calc ∑ i ∈ (Finset.Icc k i₀).attach, ENNReal.ofReal (((2 : ℝ) ^ i.1 * r) ^ (-(s * p)) *
          μ.real (dBall O r i.1) ^ oneSubDivQ p q)
    _ = ∑ j ∈ (Finset.Icc k i₀).attach.image f, ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ oneSubDivQ p q := by
        conv_rhs => rw [Finset.sum_image (g := f) fun _ _ _ _ h ↦
          Subtype.ext (congrArg (Subtype.val : Sidx → ℕ) h)]
        exact Finset.sum_congr rfl fun i _ ↦ (hterm i.1).symm
    _ ≤ ∑' j : Sidx, ENNReal.ofReal ((2 : ℝ) ^ j.1 * r) ^ (-(s * p)) *
          (μ (ball O ((2 : ℝ) ^ j.1 * r))) ^ oneSubDivQ p q :=
        sum_le_hasSum _ (fun _ _ ↦ zero_le) CompleteLattice.summable.hasSum
    _ ≤ _ := ((hasDyadicTail_iff.mp hDT).2 hr (hdiam_j k hk)).trans_eq
        (by rw [hterm k, ← ENNReal.ofReal_mul hCDT0])

theorem hasDyadicTail_compl_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {O : X} {s p : ℝ} {q : ℝ≥0∞} {C_DT : ℝ}
    (hDT : HasDyadicTail μ O s p q C_DT) {r : ℝ} (hr : 0 < r) {i₀ : ℕ}
    (hdiam : ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X)) :
    ∑' m : {m : ℕ // i₀ ≤ m ∧ ENNReal.ofReal ((2 : ℝ) ^ m * r) ≤ ediam (univ : Set X)},
        ENNReal.ofReal (((2 : ℝ) ^ m.1 * r) ^ (-(s * p))) *
          (μ (dBall O r m.1)) ^ (oneSubDivQ p q) ≤
      ENNReal.ofReal C_DT * (ENNReal.ofReal (((2 : ℝ) ^ i₀ * r) ^ (-(s * p))) *
        (μ (dBall O r i₀)) ^ (oneSubDivQ p q)) := by
  have hdiam0 : ENNReal.ofReal ((2 : ℝ) ^ i₀ * r) ≤ ediam (univ : Set X) :=
    (ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) < (2 : ℝ) ^ i₀ * r by positivity])).trans
      hdiam.le
  simpa only [ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ _ * r), dBall_def]
    using (hasDyadicTail_iff.mp hDT).2 hr hdiam0

theorem sum_dAnn_holder_real_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {cRD : ℝ≥0} {μ : Measure X} (hRD : IsReverseDoublingMeasureWith cRD μ)
    [IsFiniteMeasureOnBounded μ] (O : X) {p θ η : ℝ} (hp1 : 1 < p)
    (hθ : 0 < θ) (hθ_le : θ ≤ p) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ} {i₀ : ℕ}, 0 < r →
      ENNReal.ofReal (4 * ((2 : ℝ) ^ i₀ * r)) < ediam (univ : Set X) →
      ∀ {b : ℕ → ℝ}, (∀ k, 0 ≤ b k) → b 0 = 0 → ∀ {i : ℕ}, i ≤ i₀ →
        ∑ j ∈ Finset.range i, μ.real (dAnn O r j) ^ η * (∑ k ∈ Finset.Icc j i, b k) ^ θ ≤
          C * ∑ k ∈ Finset.Icc 1 i, μ.real (dBall O r k) ^ η * b k ^ θ := by
  obtain ⟨σ, hσ, cσ, hcσ, hRD_b⟩ := hRD.exists_iterated_bound
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let δ₀ : ℝ := σ * η / (2 * θ); have hδ₀ : 0 < δ₀ := by positivity
  have hγ : 0 < σ * η - δ₀ * θ := by dsimp [δ₀]; field_simp [hθ.ne']; linarith [mul_pos hσ hη]
  let p' : ℝ := p / (p - 1)
  have hA : 0 < (1 - (2 : ℝ) ^ (-(δ₀ * p')))⁻¹ := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (mul_pos hδ₀
      (div_pos hp0 (sub_pos.mpr hp1))))))
  let C_hold : ℝ := ((1 - (2 : ℝ) ^ (-(δ₀ * p')))⁻¹ ^ (p - 1)) ^ (θ / p)
  let C_rd : ℝ := (max cσ 1) ^ η * (1 - (2 : ℝ) ^ (-(σ * η - δ₀ * θ)))⁻¹
  have hCh : 0 < C_hold := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hA _) _
  have hCrd : 0 < C_rd := mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hγ))))
  refine ⟨C_hold * C_rd, mul_pos hCh hCrd, fun {r i₀} hr hdiam {b} hb hb0 {i} hii₀ ↦ ?_⟩
  have hbp : ∀ k, 0 ≤ b k ^ p := fun k ↦ Real.rpow_nonneg (hb k) _
  have hbθ : ∀ k, 0 ≤ b k ^ θ := fun k ↦ Real.rpow_nonneg (hb k) _
  have hS : ∀ j, (∑ k ∈ Finset.Icc j i, b k) ^ θ ≤ C_hold * (2 : ℝ) ^ (-(j : ℝ) * δ₀ * θ) *
      ∑ k ∈ Finset.Icc 1 i, if j ≤ k then b k ^ θ * (2 : ℝ) ^ ((k : ℝ) * δ₀ * θ) else 0 :=
    fun j ↦ by
      have hh := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ hb k) _)
        (real_holder_Icc_weight_rpow hp1 hδ₀ j i b fun k _ ↦ hb k) (div_pos hθ hp0).le
      rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ hb k), mul_div_cancel₀ _ hp0.ne',
        Real.mul_rpow (by positivity) (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
          (hbp k)), Real.mul_rpow (Real.rpow_nonneg hA.le _) (by positivity),
        ← Real.rpow_mul zero_le_two, show -(j : ℝ) * δ₀ * p * (θ / p) = -(j : ℝ) * δ₀ * θ by
          field_simp [hp0.ne']] at hh
      have hr_le : (∑ k ∈ Finset.Icc j i, (2 : ℝ) ^ ((k : ℝ) * δ₀ * p) * b k ^ p) ^ (θ / p) ≤
          ∑ k ∈ Finset.Icc j i, b k ^ θ * (2 : ℝ) ^ ((k : ℝ) * δ₀ * θ) :=
        (real_rpow_sum_le_sum_rpow _ _ (fun k _ ↦ mul_nonneg (by positivity) (hbp k))
          (div_pos hθ hp0) ((div_le_one hp0).mpr hθ_le)).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [Real.mul_rpow (by positivity) (hbp k), ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul (hb k), mul_div_cancel₀ _ hp0.ne',
              show (k : ℝ) * δ₀ * p * (θ / p) = (k : ℝ) * δ₀ * θ by field_simp [hp0.ne'],
              mul_comm])
      have hsplit : ∑ k ∈ Finset.Icc j i, b k ^ θ * (2 : ℝ) ^ ((k : ℝ) * δ₀ * θ) ≤
          ∑ k ∈ Finset.Icc 1 i, if j ≤ k then b k ^ θ * (2 : ℝ) ^ ((k : ℝ) * δ₀ * θ) else 0 := by
        rw [← Finset.sum_filter]
        rcases Nat.eq_zero_or_pos j with rfl | _
        · rw [show Finset.Icc 0 i = insert 0 (Finset.Icc 1 i) by
              ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp), hb0, Real.zero_rpow hθ.ne', zero_mul, zero_add]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_filter.mpr
            ⟨hk, Nat.zero_le _⟩) fun k _ _ ↦ mul_nonneg (hbθ k) (by positivity)
        · exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
              (Finset.mem_Icc.mp hk).2⟩, (Finset.mem_Icc.mp hk).1⟩)
            fun k _ _ ↦ mul_nonneg (hbθ k) (by positivity)
      exact hh.trans (mul_le_mul_of_nonneg_left (hr_le.trans hsplit) (by positivity))
  have hinner : ∀ k ∈ Finset.Icc 1 i,
      (∑ j ∈ Finset.range i, if j ≤ k then μ.real (dAnn O r j) ^ η *
        (2 : ℝ) ^ (-(j : ℝ) * δ₀ * θ) else 0) * (b k ^ θ * (2 : ℝ) ^ ((k : ℝ) * δ₀ * θ)) ≤
        C_rd * (μ.real (dBall O r k) ^ η * b k ^ θ) := fun k hk ↦ by
    have hki₀ : k ≤ i₀ := (Finset.mem_Icc.mp hk).2.trans hii₀
    have hsum_j : ∑ j ∈ Finset.range i, (if j ≤ k then μ.real (dAnn O r j) ^ η *
          (2 : ℝ) ^ (-(j : ℝ) * δ₀ * θ) else 0) ≤
        C_rd * (2 : ℝ) ^ (-(k : ℝ) * δ₀ * θ) * μ.real (dBall O r k) ^ η := by
      rw [← Finset.sum_filter]
      calc ∑ j ∈ (Finset.range i).filter (fun j ↦ j ≤ k),
            μ.real (dAnn O r j) ^ η * (2 : ℝ) ^ (-(j : ℝ) * δ₀ * θ)
        _ ≤ ∑ j ∈ Finset.Icc 0 k, μ.real (dAnn O r j) ^ η * (2 : ℝ) ^ (-(j : ℝ) * δ₀ * θ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_Icc.mpr
              ⟨Nat.zero_le _, (Finset.mem_filter.mp hj).2⟩) fun _ _ _ ↦ by positivity
        _ ≤ ∑ j ∈ Finset.Icc 0 k, (max cσ 1) ^ η * μ.real (dBall O r k) ^ η *
              (2 : ℝ) ^ (-(k : ℝ) * δ₀ * θ) * (2 : ℝ) ^ (-((k - j : ℕ) : ℝ) * (σ * η - δ₀ * θ)) :=
            Finset.sum_le_sum fun j hj ↦ by
              have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
              have hkj : (k : ℝ) = (j : ℝ) + ((k - j : ℕ) : ℝ) := by
                exact_mod_cast (Nat.add_sub_of_le hjk).symm
              have hμ := (Real.rpow_le_rpow measureReal_nonneg
                (measureReal_dAnn_le_two_pow_mul_dBall O hcσ hRD_b hr hjk hki₀ hdiam)
                hη.le).trans_eq (by
                  rw [Real.mul_rpow (by positivity) measureReal_nonneg,
                    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
                    mul_assoc (-((k - j : ℕ) : ℝ))])
              refine (mul_le_mul_of_nonneg_right hμ (by positivity)).trans_eq ?_
              calc _ = max cσ 1 ^ η * μ.real (dBall O r k) ^ η *
                      ((2 : ℝ) ^ (-((k - j : ℕ) : ℝ) * (σ * η)) *
                        (2 : ℝ) ^ (-(j : ℝ) * δ₀ * θ)) := by ring
                _ = max cσ 1 ^ η * μ.real (dBall O r k) ^ η *
                      ((2 : ℝ) ^ (-(k : ℝ) * δ₀ * θ) *
                        (2 : ℝ) ^ (-((k - j : ℕ) : ℝ) * (σ * η - δ₀ * θ))) := by
                      rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
                        show -((k - j : ℕ) : ℝ) * (σ * η) + -(j : ℝ) * δ₀ * θ =
                          -(k : ℝ) * δ₀ * θ + -((k - j : ℕ) : ℝ) * (σ * η - δ₀ * θ) by
                          rw [hkj]; ring]
                _ = _ := by ring
        _ = ((max cσ 1) ^ η * μ.real (dBall O r k) ^ η * (2 : ℝ) ^ (-(k : ℝ) * δ₀ * θ)) *
              ∑ j ∈ Finset.Icc 0 k, (2 : ℝ) ^ (-((k - j : ℕ) : ℝ) * (σ * η - δ₀ * θ)) := by
            rw [← Finset.mul_sum]
        _ ≤ _ := (mul_le_mul_of_nonneg_left (real_sum_two_pow_inj_le (f := fun j ↦ k - j)
              (fun a ha b hb h ↦ by
                have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2
                dsimp only at h; omega) hγ) (by positivity)).trans_eq (by dsimp [C_rd]; ring)
    refine (mul_le_mul_of_nonneg_right hsum_j (mul_nonneg (hbθ k) (by positivity))).trans_eq ?_
    calc _ = C_rd * (μ.real (dBall O r k) ^ η * b k ^ θ) *
          ((2 : ℝ) ^ (-(k : ℝ) * δ₀ * θ) * (2 : ℝ) ^ ((k : ℝ) * δ₀ * θ)) := by ring
      _ = _ := by rw [← Real.rpow_add zero_lt_two,
          show -(k : ℝ) * δ₀ * θ + (k : ℝ) * δ₀ * θ = 0 by ring, Real.rpow_zero, mul_one]
  calc ∑ j ∈ Finset.range i, μ.real (dAnn O r j) ^ η * (∑ k ∈ Finset.Icc j i, b k) ^ θ
    _ ≤ ∑ j ∈ Finset.range i, ∑ k ∈ Finset.Icc 1 i, if j ≤ k then
          C_hold * (μ.real (dAnn O r j) ^ η * (2 : ℝ) ^ (-(j : ℝ) * δ₀ * θ)) *
            (b k ^ θ * (2 : ℝ) ^ ((k : ℝ) * δ₀ * θ)) else 0 := Finset.sum_le_sum fun j _ ↦ by
        refine (mul_le_mul_of_nonneg_left (hS j) (Real.rpow_nonneg measureReal_nonneg _)).trans_eq
          ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> [ring; simp]
    _ = C_hold * ∑ k ∈ Finset.Icc 1 i, (∑ j ∈ Finset.range i, if j ≤ k then
          μ.real (dAnn O r j) ^ η * (2 : ℝ) ^ (-(j : ℝ) * δ₀ * θ) else 0) *
          (b k ^ θ * (2 : ℝ) ^ ((k : ℝ) * δ₀ * θ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> [ring; simp]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hCh.le).trans_eq
        (by rw [← Finset.mul_sum, ← mul_assoc])

theorem abs_comb_sub_le {X : Type*} {i₀ : ℕ} {b : ℕ → ℝ} {v : ℕ → X → ℝ}
    (hb : ∀ k, 0 ≤ b k) {t : Finset ℕ} (ht : t ⊆ Finset.Icc 1 i₀) {x y : X}
    (heq : ∀ k ∈ Finset.Icc 1 i₀, k ∉ t → v k x = v k y) :
    |(∑ k ∈ Finset.Icc 1 i₀, b k * v k x) - ∑ k ∈ Finset.Icc 1 i₀, b k * v k y| ≤
      ∑ k ∈ t, b k * |v k x - v k y| := by
  have hsum : (∑ k ∈ Finset.Icc 1 i₀, b k * v k x) - ∑ k ∈ Finset.Icc 1 i₀, b k * v k y =
      ∑ k ∈ t, b k * (v k x - v k y) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff ht, Finset.sum_eq_zero (fun k hk ↦ by
      obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk; rw [heq k hk1 hk2, sub_self]), zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hb k)])

theorem abs_comb_sub_le_Icc {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {O : X} {r : ℝ} (hr : 0 < r) {i₀ a c : ℕ} (hc : c ≤ i₀) {b : ℕ → ℝ}
    (hb : ∀ k, 0 ≤ b k) {v : ℕ → X → ℝ}
    (hv : ∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k))
    {x y : X} (hx_lo : 1 ≤ a → x ∉ dBall O r (a - 1)) (hy_lo : 1 ≤ a → y ∉ dBall O r (a - 1))
    (hx_hi : c < i₀ → x ∈ dBall O r c) (hy_hi : c < i₀ → y ∈ dBall O r c) :
    |(∑ k ∈ Finset.Icc 1 i₀, b k * v k x) - ∑ k ∈ Finset.Icc 1 i₀, b k * v k y| ≤
      ∑ k ∈ Finset.Icc a c, b k := by
  let t : Finset ℕ := Finset.Icc (max 1 a) c
  have ht : t ⊆ Finset.Icc 1 i₀ := fun k hk ↦ Finset.mem_Icc.mpr
    ⟨(le_max_left 1 a).trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hc⟩
  refine (abs_comb_sub_le hb ht fun k hk hnt ↦ ?_).trans ((Finset.sum_le_sum fun k hk ↦
    mul_le_of_le_one_right (hb k) (abs_sub_le_iff.mpr
      ⟨by linarith [(hv k (ht hk)).le_one x, (hv k (ht hk)).nonneg y],
       by linarith [(hv k (ht hk)).le_one y, (hv k (ht hk)).nonneg x]⟩)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_Icc.mpr
      ⟨(le_max_right 1 a).trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩)
      fun _ _ _ ↦ hb _))
  obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk; simp only [t, Finset.mem_Icc, not_and, not_le] at hnt
  by_cases hk_lt : k < max 1 a
  · have ha1 : 1 ≤ a := by omega
    rw [(hv k hk).zero_compl fun hx ↦ hx_lo ha1 (dBall_subset_dBall_of_le O hr (by omega) hx),
      (hv k hk).zero_compl fun hy ↦ hy_lo ha1 (dBall_subset_dBall_of_le O hr (by omega) hy)]
  · have hci : c < i₀ := lt_of_lt_of_le (hnt (not_lt.mp hk_lt)) hk2
    rw [(hv k hk).eq_one_of_mem (dBall_subset_dBall_of_le O hr (by omega) (hx_hi hci)),
      (hv k hk).eq_one_of_mem (dBall_subset_dBall_of_le O hr (by omega) (hy_hi hci))]

theorem dist_dAnn_ge {X : Type*} [PseudoMetricSpace X] {O : X} {r : ℝ} (hr : 0 < r)
    {i j : ℕ} (hij : i + 2 ≤ j) {x y : X} (hx : x ∈ dAnn O r i) (hy : y ∈ dAnn O r j) :
    (2 : ℝ) ^ j * r / 4 ≤ dist x y ∧ dist O x + (2 : ℝ) ^ j * r ≤ 8 * ((2 : ℝ) ^ j * r / 4) := by
  have hx' : dist O x < (2 : ℝ) ^ i * r := by
    rw [dist_comm]; exact mem_ball.mp (by rw [← dBall_def]; exact dAnn_subset_dBall O r i hx)
  have hy' : (2 : ℝ) ^ (j - 1) * r ≤ dist O y := by
    cases j with
    | zero => omega
    | succ m =>
      rw [dAnn_succ, dBall_def, dBall_def] at hy
      exact not_lt.mp (by simpa [mem_ball, dist_comm] using hy.2)
  have h2j : (2 : ℝ) ^ j * r = 2 * ((2 : ℝ) ^ (j - 1) * r) := by
    cases j with | zero => omega | succ m => rw [Nat.succ_sub_one, pow_succ']; ring
  have h4 : 4 * ((2 : ℝ) ^ i * r) ≤ (2 : ℝ) ^ j * r := by
    have : (2 : ℝ) ^ (i + 2) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ one_le_two hij
    have : (2 : ℝ) ^ (i + 2) = 4 * (2 : ℝ) ^ i := by rw [pow_add]; ring
    nlinarith
  have h8 : 8 * ((2 : ℝ) ^ j * r / 4) = 2 * ((2 : ℝ) ^ j * r) := by ring
  have hpos : 0 < (2 : ℝ) ^ j * r := by positivity
  exact ⟨by linarith [dist_triangle O x y], by linarith⟩

theorem dist_dAnn_compl_ge {X : Type*} [PseudoMetricSpace X] {O : X} {r : ℝ} (hr : 0 < r)
    {i m : ℕ} (him : i < m) {x y : X} (hx : x ∈ dAnn O r i) (hy : y ∉ dBall O r m) :
    (2 : ℝ) ^ m * r / 2 ≤ dist x y ∧ dist O x + (2 : ℝ) ^ m * r ≤ 8 * ((2 : ℝ) ^ m * r / 2) := by
  have hx' : dist O x < (2 : ℝ) ^ i * r := by
    rw [dist_comm]; exact mem_ball.mp (by rw [← dBall_def]; exact dAnn_subset_dBall O r i hx)
  have hy' : (2 : ℝ) ^ m * r ≤ dist O y :=
    not_lt.mp (by simpa [dBall_def, mem_ball, dist_comm] using hy)
  have h2 : 2 * ((2 : ℝ) ^ i * r) ≤ (2 : ℝ) ^ m * r := by
    have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two him
    have : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ']
    nlinarith
  have h8 : 8 * ((2 : ℝ) ^ m * r / 2) = 4 * ((2 : ℝ) ^ m * r) := by ring
  have hpos : 0 < (2 : ℝ) ^ m * r := by positivity
  exact ⟨by linarith [dist_triangle O x y], by linarith⟩

theorem upperSet_subset {X : Type*} [PseudoMetricSpace X] {O : X} {r : ℝ} (hr : 0 < r)
    {i i₀ : ℕ} :
    upperSet O r i ⊆ (⋃ j ∈ Finset.Icc (i + 2) i₀, dAnn O r j) ∪ (dBall O r i₀)ᶜ := by
  rw [upperSet_def]
  intro y hy; by_cases hy0 : y ∈ dBall O r i₀
  · rw [dBall_eq_biUnion_dAnn O hr i₀, mem_iUnion₂] at hy0; obtain ⟨j, hj, hyj⟩ := hy0
    have hji : i + 2 ≤ j := by
      by_contra! hle
      exact hy (dBall_subset_dBall_of_le O hr (by omega) (dAnn_subset_dBall O r j hyj))
    exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hji,
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩, hyj⟩)
  · exact Or.inr hy0

theorem abs_comb_sub_dAnn {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {O : X} {r : ℝ} (hr : 0 < r) {i₀ i j : ℕ} (hij : i ≤ j) (hj : j ≤ i₀) {b : ℕ → ℝ}
    (hb : ∀ k, 0 ≤ b k) {v : ℕ → X → ℝ}
    (hv : ∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k))
    {x y : X} (hx : x ∈ dAnn O r i) (hy : y ∈ dAnn O r j) :
    |(∑ k ∈ Finset.Icc 1 i₀, b k * v k x) - ∑ k ∈ Finset.Icc 1 i₀, b k * v k y| ≤
      ∑ k ∈ Finset.Icc i j, b k :=
  abs_comb_sub_le_Icc hr hj hb hv
    (fun _ ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hx' : x ∈ dAnn O r (k + 1) := by simpa [hk, Nat.succ_eq_add_one] using hx
      rw [dAnn_succ] at hx'; simpa [hk] using hx'.2)
    (fun _ hy1 ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hy' : y ∈ dAnn O r (k + 1) := by simpa [hk, Nat.succ_eq_add_one] using hy
      rw [dAnn_succ] at hy'; exact hy'.2 (dBall_subset_dBall_of_le O hr (by omega) hy1))
    (fun _ ↦ dBall_subset_dBall_of_le O hr hij (dAnn_subset_dBall O r i hx))
    (fun _ ↦ dAnn_subset_dBall O r j hy)

theorem abs_comb_sub_dAnn_compl {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {O : X} {r : ℝ} (hr : 0 < r) {i₀ i : ℕ} (hi : i ≤ i₀) {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    {v : ℕ → X → ℝ}
    (hv : ∀ k ∈ Finset.Icc 1 i₀, IsCapAdmissible (dBall O r (k - 1)) (dBall O r k) (v k))
    {x y : X} (hx : x ∈ dAnn O r i) (hy : y ∉ dBall O r i₀) :
    |(∑ k ∈ Finset.Icc 1 i₀, b k * v k x) - ∑ k ∈ Finset.Icc 1 i₀, b k * v k y| ≤
      ∑ k ∈ Finset.Icc i i₀, b k :=
  abs_comb_sub_le_Icc hr le_rfl hb hv
    (fun _ ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hx' : x ∈ dAnn O r (k + 1) := by simpa [hk, Nat.succ_eq_add_one] using hx
      rw [dAnn_succ] at hx'; simpa [hk] using hx'.2)
    (fun _ hy1 ↦ hy (dBall_subset_dBall_of_le O hr (by omega) hy1))
    (fun h ↦ absurd h (lt_irrefl _)) (fun h ↦ absurd h (lt_irrefl _))

theorem sum_row_ennreal_le_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnBounded μ] (O : X) {r sp C₁ C₂ : ℝ} (hr : 0 < r)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {ι : Type*} (t : Finset ι) (lhs : ι → ℝ≥0∞)
    (f : ι → ℝ) (hf0 : ∀ i ∈ t, 0 ≤ f i) (hrow : ∀ i ∈ t, lhs i ≤ ENNReal.ofReal (C₁ * f i))
    {i₀ : ℕ} {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {p : ℝ}
    (hreal : ∑ i ∈ t, f i ≤
      C₂ * ∑ m ∈ Finset.Icc 1 i₀, μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp) * b m ^ p) :
    ∑ i ∈ t, lhs i ≤
      ENNReal.ofReal (C₁ * C₂) * ∑ m ∈ Finset.Icc 1 i₀, ENNReal.ofReal (b m ^ p) *
        (μ (dBall O r m) / ENNReal.ofReal (((2 : ℝ) ^ m * r) ^ sp)) := by
  calc ∑ i ∈ t, lhs i
    _ ≤ ENNReal.ofReal (∑ i ∈ t, C₁ * f i) := (Finset.sum_le_sum hrow).trans_eq
        (ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg hC₁ (hf0 i hi)).symm
    _ ≤ ENNReal.ofReal ((C₁ * C₂) * ∑ m ∈ Finset.Icc 1 i₀,
          μ.real (dBall O r m) * ((2 : ℝ) ^ m * r) ^ (-sp) * b m ^ p) :=
        ENNReal.ofReal_le_ofReal (by rw [← Finset.mul_sum, mul_assoc]
                                     exact mul_le_mul_of_nonneg_left hreal hC₁)
    _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hC₁ hC₂), ENNReal.ofReal_sum_of_nonneg fun m _ ↦
          mul_nonneg (mul_nonneg measureReal_nonneg (by positivity)) (Real.rpow_nonneg (hb m) _)]
        refine congrArg (_ * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
        rw [measure_dBall_eq_ofReal μ O r m, Real.rpow_neg (by positivity),
          ENNReal.ofReal_mul (mul_nonneg measureReal_nonneg (inv_nonneg.mpr (by positivity))),
          ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_inv_of_pos (by positivity),
          ← div_eq_mul_inv]; ring

end DyadicSetup

end Papers.arxiv_2610_24752

end
