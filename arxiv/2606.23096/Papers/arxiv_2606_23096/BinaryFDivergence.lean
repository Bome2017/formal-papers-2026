module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Minimax Quantile Lower Bounds for Interactive Statistical
   Decision Making with Privacy", arXiv:2606.23096 (v1), https://arxiv.org/abs/2606.23096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Binary $f$-Divergences, Monotonicity, and Event Data-Processing Contraction

This module develops the binary $f$-divergence machinery underlying the High-Probability
Interactive Fano converse in Section IV.B of Raghav Bongole,
Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, *"Minimax Quantile Lower Bounds for
Interactive Statistical Decision Making with Privacy"* (`arXiv:2606.23096v1`):

1. **Clamped Bernoulli distributions**:
   - Clamped unit-interval projection `clampUnit` and Bernoulli law `bernoulliLaw p`
     (`\mathrm{Bern}(p)` on `Bool`).
2. **Truncated binary $f$-divergences and monotonicity**:
   - Truncated binary $f$-divergence `fanoBinaryDiv f ε p` (`d_{f, \epsilon}(p)`).
   - Closed-form interior formula `fDiv_bernoulliLaw_of_mem_Ioo` and boundary evaluations.
   - Monotonicity `fDiv_bernoulliLaw_mono_left_of_ge` of
     `x \mapsto D_f(\mathrm{Bern}(x) \Vert \mathrm{Bern}(q))` for `0 \le q \le x_1 \le x_2 \le 1`.
3. **Event and prior-averaged data-processing contractions**:
   - Event indicator contraction `fDiv_bernoulliLaw_measureReal_le_fDiv`.
   - Prior-averaged Jensen inequality `fDiv_bernoulliLaw_integral_le` via countable rational
     supporting envelopes.

## Main declarations

- `Papers.arxiv_2606_23096.clampUnit`: clamps a real number into `unitInterval`.
- `Papers.arxiv_2606_23096.bernoulliLaw`: Bernoulli probability measure `\mathrm{Bern}(p)`.
- `Papers.arxiv_2606_23096.fanoBinaryDiv`: truncated binary $f$-divergence `d_{f, \epsilon}(p)`.
- `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_of_mem_Ioo`: interior closed form of binary
  $f$-divergences.
- `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_zero_right_of_pos`: boundary divergence against
  `\mathrm{Bern}(0)`.
- `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_mono_left_of_ge`: monotonicity of
  `x \mapsto D_f(\mathrm{Bern}(x) \Vert \mathrm{Bern}(q))` on `[q, 1]`.
- `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_measureReal_le_fDiv`: event data-processing
  contraction for $f$-divergences.
- `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_integral_le`: prior-averaged Jensen bound for binary
  $f$-divergences.

## Source correspondence

- `\label{thm:hp-interactive-fano}` (binary $f$-divergence definitions, monotonicity, and
  data-processing steps) → `Papers.arxiv_2606_23096.bernoulliLaw`,
  `Papers.arxiv_2606_23096.fanoBinaryDiv`,
  `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_mono_left_of_ge`,
  `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_measureReal_le_fDiv`,
  `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_integral_le`

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_23096

variable {𝓜 𝒳 : Type*} [MeasurableSpace 𝒳]

/-! ### Clamped Bernoulli distributions and truncated binary $f$-divergence -/

/-- Clamps a real number `p : ℝ` into `unitInterval = [0, 1]`. -/
def clampUnit (p : ℝ) : unitInterval :=
  ⟨min (max p 0) 1, le_min (le_max_right p 0) zero_le_one, min_le_right _ 1⟩

@[simp, grind =]
theorem coe_clampUnit_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (clampUnit p : ℝ) = p := by
  change min (max p 0) 1 = p
  rw [max_eq_left hp.1, min_eq_left hp.2]

/-- The Bernoulli probability distribution `\mathrm{Bern}(p)` on `Bool`, assigning mass
`clampUnit p` to `true` and `1 - clampUnit p` to `false`. -/
noncomputable def bernoulliLaw (p : ℝ) : Measure Bool :=
  bernoulliMeasure true false (clampUnit p)

theorem bernoulliLaw_def (p : ℝ) :
    bernoulliLaw p = bernoulliMeasure true false (clampUnit p) := by
  rfl

/-- Every `bernoulliLaw p` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_bernoulliLaw (p : ℝ) :
    IsProbabilityMeasure (bernoulliLaw p) := by
  rw [bernoulliLaw_def]
  infer_instance

theorem bernoulliLaw_real_true_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (bernoulliLaw p).real {true} = p := by
  rw [bernoulliLaw_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem (clampUnit p) (measurableSet_singleton true)
      rfl (by simp),
    coe_clampUnit_of_mem_Icc hp]

theorem bernoulliLaw_real_false_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (bernoulliLaw p).real {false} = 1 - p := by
  rw [bernoulliLaw_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem (clampUnit p) (measurableSet_singleton false)
      (by simp) rfl,
    coe_clampUnit_of_mem_Icc hp]

/-- For `p ∈ [0, 1]`, `(bernoulliLaw p) {true} = ENNReal.ofReal p`. -/
theorem bernoulliLaw_apply_true_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    bernoulliLaw p {true} = ENNReal.ofReal p := by
  rw [← ofReal_measureReal, bernoulliLaw_real_true_of_mem_Icc hp]

/-- For `p ∈ [0, 1]`, `(bernoulliLaw p) {false} = ENNReal.ofReal (1 - p)`. -/
theorem bernoulliLaw_apply_false_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    bernoulliLaw p {false} = ENNReal.ofReal (1 - p) := by
  rw [← ofReal_measureReal, bernoulliLaw_real_false_of_mem_Icc hp]

/-- The truncated binary $f$-divergence function
`d_{f, \epsilon}(p) := D_f(\mathrm{Bern}(1 - \epsilon) \Vert \mathrm{Bern}(p))`
if `p \le 1 - \epsilon`, and `0` if `p > 1 - \epsilon`. -/
noncomputable def fanoBinaryDiv (f : ℝ → ℝ) (ε p : ℝ) : ℝ≥0∞ :=
  if p ≤ 1 - ε then fDiv f (bernoulliLaw (1 - ε)) (bernoulliLaw p) else 0

theorem fanoBinaryDiv_def (f : ℝ → ℝ) (ε p : ℝ) :
    fanoBinaryDiv f ε p =
      if p ≤ 1 - ε then fDiv f (bernoulliLaw (1 - ε)) (bernoulliLaw p) else 0 := by
  rfl

theorem fanoBinaryDiv_of_le (f : ℝ → ℝ) {ε p : ℝ} (h : p ≤ 1 - ε) :
    fanoBinaryDiv f ε p = fDiv f (bernoulliLaw (1 - ε)) (bernoulliLaw p) := by
  rw [fanoBinaryDiv_def, ite_eq_left h]

theorem fanoBinaryDiv_of_gt (f : ℝ → ℝ) {ε p : ℝ} (h : 1 - ε < p) :
    fanoBinaryDiv f ε p = 0 := by
  rw [fanoBinaryDiv_def, ite_eq_right (not_le.mpr h)]

@[simp, grind =]
theorem fanoBinaryDiv_self {f : ℝ → ℝ} (hf1 : f 1 = 0) (ε : ℝ) :
    fanoBinaryDiv f ε (1 - ε) = 0 := by
  rw [fanoBinaryDiv_of_le f le_rfl, fDiv_self hf1]

/-! ### Binary $f$-divergence formula, monotonicity, and data-processing -/

/-- Closed-form binary $f$-divergence on `Bool` for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem fDiv_bernoulliLaw_of_mem_Ioo (f : ℝ → ℝ) {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    fDiv f (bernoulliLaw p) (bernoulliLaw q) =
      ENNReal.ofReal q * fDivIntegrand f (p / q) +
        ENNReal.ofReal (1 - q) * fDivIntegrand f ((1 - p) / (1 - q)) := by
  have hq_Icc : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  have hQ_true : bernoulliLaw q {true} = ENNReal.ofReal q :=
    bernoulliLaw_apply_true_of_mem_Icc hq_Icc
  have hQ_false : bernoulliLaw q {false} = ENNReal.ofReal (1 - q) :=
    bernoulliLaw_apply_false_of_mem_Icc hq_Icc
  have hQ_true_ne : bernoulliLaw q {true} ≠ 0 := by
    rw [hQ_true]
    exact (ENNReal.ofReal_pos.mpr hq.1).ne'
  have hQ_false_ne : bernoulliLaw q {false} ≠ 0 := by
    rw [hQ_false]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hq.2)).ne'
  have hQ_ne : ∀ b : Bool, bernoulliLaw q {b} ≠ 0 := by
    rintro (_ | _)
    · exact hQ_false_ne
    · exact hQ_true_ne
  have hPQ : bernoulliLaw p ≪ bernoulliLaw q :=
    TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hQ_ne
  have hrn_true : ((bernoulliLaw p).rnDeriv (bernoulliLaw q) true).toReal = p / q := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ_true_ne (measure_ne_top _ _),
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def,
      bernoulliLaw_real_true_of_mem_Icc hp, bernoulliLaw_real_true_of_mem_Icc hq_Icc]
  have hrn_false : ((bernoulliLaw p).rnDeriv (bernoulliLaw q) false).toReal =
      (1 - p) / (1 - q) := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ_false_ne (measure_ne_top _ _),
      ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def,
      bernoulliLaw_real_false_of_mem_Icc hp, bernoulliLaw_real_false_of_mem_Icc hq_Icc]
  rw [fDiv_of_ac f hPQ, lintegral_fintype, Fintype.sum_bool,
    hrn_true, hrn_false, hQ_true, hQ_false, mul_comm (fDivIntegrand f (p / q)),
    mul_comm (fDivIntegrand f ((1 - p) / (1 - q)))]

/-- Boundary evaluation `D_f(\mathrm{Bern}(v) \Vert \mathrm{Bern}(0)) = \infty` for `0 < v ≤ 1`. -/
theorem fDiv_bernoulliLaw_zero_right_of_pos (f : ℝ → ℝ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ 1) :
    fDiv f (bernoulliLaw v) (bernoulliLaw 0) = ⊤ := by
  refine fDiv_of_not_ac f fun hac ↦ ?_
  have h0 : bernoulliLaw 0 {true} = 0 := by
    rw [bernoulliLaw_apply_true_of_mem_Icc ⟨le_rfl, zero_le_one⟩, ENNReal.ofReal_zero]
  have hv : bernoulliLaw v {true} = 0 := hac h0
  rw [bernoulliLaw_apply_true_of_mem_Icc ⟨hv0.le, hv1⟩] at hv
  exact (ENNReal.ofReal_pos.mpr hv0).ne' hv

private lemma fDiv_bernoulliLaw_one_right_of_lt_one (f : ℝ → ℝ) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    fDiv f (bernoulliLaw v) (bernoulliLaw 1) = ⊤ := by
  refine fDiv_of_not_ac f fun hac ↦ ?_
  have h1 : bernoulliLaw 1 {false} = 0 := by
    rw [bernoulliLaw_apply_false_of_mem_Icc ⟨zero_le_one, le_rfl⟩, sub_self, ENNReal.ofReal_zero]
  have hv : bernoulliLaw v {false} = 0 := hac h1
  rw [bernoulliLaw_apply_false_of_mem_Icc ⟨hv0, hv1.le⟩] at hv
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hv1)).ne' hv

private lemma fDivIntegrand_convex_one_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {t v : ℝ} (ht : 0 ≤ t) (hv : v ∈ Icc (0 : ℝ) 1) :
    fDivIntegrand f ((1 - v) + v * t) ≤ fDivIntegrand f t := by
  set a := fDivSubgrad f
  have ha : ∀ s > 0, a * (s - 1) ≤ f s := fun s hs ↦ fDivSubgrad_spec hf hf1 hs
  rcases hv.1.eq_or_lt with rfl | hv0
  · simp [fDivIntegrand_one hf1]
  rcases hv.2.eq_or_lt with rfl | hv1
  · simp
  rcases ht.eq_or_lt with rfl | ht0
  · rw [mul_zero, add_zero, fDivIntegrand_def, fDivIntegrand_def,
      fDivShifted_of_pos f a (sub_pos.mpr hv1), fDivShifted_of_nonpos f a le_rfl]
    exact le_iSup (fun s : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (f s - a * (s - 1)))
      ⟨1 - v, sub_pos.mpr hv1, sub_lt_self 1 hv0⟩
  · have hcomb_pos : 0 < (1 - v) + v * t :=
      add_pos (sub_pos.mpr hv1) (mul_pos hv0 ht0)
    rw [fDivIntegrand_def, fDivIntegrand_def, fDivShifted_of_pos f a hcomb_pos,
      fDivShifted_of_pos f a ht0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcvx := hf.2 zero_lt_one ht0 (sub_nonneg.mpr hv.2) hv.1 (by ring)
    simp only [smul_eq_mul, mul_one, hf1, mul_zero, zero_add] at hcvx
    have hgt_nn : 0 ≤ f t - a * (t - 1) := sub_nonneg.mpr (ha t ht0)
    have hlin : f ((1 - v) + v * t) - a * (((1 - v) + v * t) - 1) ≤
        v * (f t - a * (t - 1)) := by
      linarith
    exact hlin.trans (mul_le_of_le_one_left hgt_nn hv.2)

/-- Monotonicity of binary $f$-divergences on `[q, 1]`: for any convex generator `f` on `(0, ∞)`
with `f 1 = 0` and `0 ≤ q ≤ x₁ ≤ x₂ ≤ 1`,
`D_f(\mathrm{Bern}(x₁) \Vert \mathrm{Bern}(q)) \le`
`D_f(\mathrm{Bern}(x₂) \Vert \mathrm{Bern}(q))`. -/
theorem fDiv_bernoulliLaw_mono_left_of_ge {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {q x₁ x₂ : ℝ} (hq0 : 0 ≤ q) (hqx₁ : q ≤ x₁) (hx₁x₂ : x₁ ≤ x₂)
    (hx₂1 : x₂ ≤ 1) :
    fDiv f (bernoulliLaw x₁) (bernoulliLaw q) ≤ fDiv f (bernoulliLaw x₂) (bernoulliLaw q) := by
  rcases hx₁x₂.eq_or_lt with rfl | hx_lt
  · exact le_rfl
  have hqx₂ : q < x₂ := lt_of_le_of_lt hqx₁ hx_lt
  have hq1 : q < 1 := lt_of_lt_of_le hqx₂ hx₂1
  rcases hq0.eq_or_lt with rfl | hq_pos
  · rcases hqx₁.eq_or_lt with rfl | hx₁_pos
    · rw [fDiv_self hf1]
      exact zero_le
    · rw [fDiv_bernoulliLaw_zero_right_of_pos f (lt_trans hx₁_pos hx_lt) hx₂1]
      exact le_top
  · have hq_Ioo : q ∈ Ioo (0 : ℝ) 1 := ⟨hq_pos, hq1⟩
    have hx₁_Icc : x₁ ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq0 hqx₁, le_trans hx_lt.le hx₂1⟩
    have hx₂_Icc : x₂ ∈ Icc (0 : ℝ) 1 := ⟨le_trans hq0 hqx₂.le, hx₂1⟩
    rw [fDiv_bernoulliLaw_of_mem_Ioo f hx₁_Icc hq_Ioo,
      fDiv_bernoulliLaw_of_mem_Ioo f hx₂_Icc hq_Ioo]
    set v := (x₁ - q) / (x₂ - q)
    have hv_Icc : v ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hqx₁) (sub_nonneg.mpr hqx₂.le), ?_⟩
      rw [div_le_one (sub_pos.mpr hqx₂)]
      linarith
    have h_true_eq : x₁ / q = (1 - v) + v * (x₂ / q) := by
      dsimp [v]
      field_simp [hq_pos.ne', (sub_pos.mpr hqx₂).ne']
      ring
    have h_false_eq : (1 - x₁) / (1 - q) = (1 - v) + v * ((1 - x₂) / (1 - q)) := by
      dsimp [v]
      field_simp [(sub_pos.mpr hq1).ne', (sub_pos.mpr hqx₂).ne']
      ring
    rw [h_true_eq, h_false_eq]
    gcongr
    · exact fDivIntegrand_convex_one_le hf hf1 (div_nonneg hx₂_Icc.1 hq_pos.le) hv_Icc
    · exact fDivIntegrand_convex_one_le hf hf1
        (div_nonneg (sub_nonneg.mpr hx₂1) (sub_nonneg.mpr hq1.le)) hv_Icc

/-- Event data-processing contraction for general $f$-divergences: for any convex generator `f`
on `(0, ∞)` with `f 1 = 0`, probability measures `P₀, P₁ : Measure 𝒳`, and measurable event
`s : Set 𝒳`,
`D_f(\mathrm{Bern}(P₀(s)) \Vert \mathrm{Bern}(P₁(s))) \le D_f(P₀ \Vert P₁)`. -/
theorem fDiv_bernoulliLaw_measureReal_le_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (P₀ P₁ : Measure 𝒳) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {s : Set 𝒳} (hs : MeasurableSet s) :
    fDiv f (bernoulliLaw (P₀.real s)) (bernoulliLaw (P₁.real s)) ≤ fDiv f P₀ P₁ := by
  let ind : 𝒳 → ℕ := s.indicator (fun _ ↦ 1)
  let toBool : ℕ → Bool := (· == 1)
  have hind : Measurable ind := measurable_const.indicator hs
  have htoBool : Measurable toBool := fun _ _ ↦ trivial
  have hmap (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
      Q.map (toBool ∘ ind) = bernoulliLaw (Q.real s) := by
    rw [← Measure.map_map htoBool hind,
      (hasLaw_indicator_bernoulliMeasure (1 : ℕ) hs.nullMeasurableSet (P := Q)).map_eq,
      map_bernoulliMeasure]
    have hclamp : clampUnit (Q.real s) = ⟨Q.real s, measureReal_nonneg, by simp⟩ :=
      Subtype.ext (coe_clampUnit_of_mem_Icc ⟨measureReal_nonneg, by simp⟩)
    rw [bernoulliLaw_def, hclamp]
    rfl
  rw [← hmap P₀, ← hmap P₁]
  exact fDiv_map_le hf hf1 P₀ P₁ (htoBool.comp hind)

private lemma ofReal_u_mul_fDivIntegrand_eq_iSup {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {v u : ℝ} (hv : 0 ≤ v) (hu : 0 < u) :
    let a := fDivSubgrad f
    ENNReal.ofReal u * fDivIntegrand f (v / u) =
      ⨆ r : {q : ℚ // (0 : ℝ) < q},
        ENNReal.ofReal (max 0 ((f r - a * ((r : ℝ) - 1) - fDivRightSlope f a r * r) * u +
          fDivRightSlope f a r * v)) := by
  set a := fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦ fDivSubgrad_spec hf hf1 ht
  rw [fDivIntegrand_def, fDivShifted_eq_iSup_affine hf hf1 ha (div_nonneg hv hu.le),
    ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ ?_
  rw [← ENNReal.ofReal_mul hu.le, mul_max_of_nonneg _ _ hu.le, mul_zero]
  congr 2
  field_simp [hu.ne']
  ring

private lemma affine_pair_le_fDiv_bernoulliLaw {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {v u : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (r₁ r₂ : {q : ℚ // (0 : ℝ) < q}) :
    let a := fDivSubgrad f
    let b := fun r : {q : ℚ // (0 : ℝ) < q} ↦ fDivRightSlope f a r
    let c := fun r : {q : ℚ // (0 : ℝ) < q} ↦ f r - a * ((r : ℝ) - 1) - b r * r
    ENNReal.ofReal (max 0 (c r₁ * u + b r₁ * v)) +
        ENNReal.ofReal (max 0 (c r₂ * (1 - u) + b r₂ * (1 - v))) ≤
      fDiv f (bernoulliLaw v) (bernoulliLaw u) := by
  intro a b c
  rcases hu.1.eq_or_lt with rfl | hu0
  · rcases hv.1.eq_or_lt with rfl | hv0
    · have h1 : ENNReal.ofReal (max 0 (c r₁ * 0 + b r₁ * 0)) = 0 := by simp
      have h2 : ENNReal.ofReal (max 0 (c r₂ * (1 - 0) + b r₂ * (1 - 0))) ≤
          ENNReal.ofReal 1 * fDivIntegrand f (1 / 1) := by
        rw [ofReal_u_mul_fDivIntegrand_eq_iSup hf hf1 zero_le_one zero_lt_one]
        simpa [sub_zero] using le_iSup
          (fun r : {q : ℚ // (0 : ℝ) < q} ↦ ENNReal.ofReal (max 0 (c r * 1 + b r * 1))) r₂
      rw [div_one, fDivIntegrand_one hf1, mul_zero] at h2
      rw [h1, nonpos_iff_eq_zero.mp h2, add_zero]
      exact zero_le
    · rw [fDiv_bernoulliLaw_zero_right_of_pos f hv0 hv.2]
      exact le_top
  rcases hu.2.eq_or_lt with rfl | hu1
  · rcases hv.2.eq_or_lt with rfl | hv1
    · have h1 : ENNReal.ofReal (max 0 (c r₁ * 1 + b r₁ * 1)) ≤
          ENNReal.ofReal 1 * fDivIntegrand f (1 / 1) := by
        rw [ofReal_u_mul_fDivIntegrand_eq_iSup hf hf1 zero_le_one zero_lt_one]
        exact le_iSup
          (fun r : {q : ℚ // (0 : ℝ) < q} ↦ ENNReal.ofReal (max 0 (c r * 1 + b r * 1))) r₁
      rw [div_one, fDivIntegrand_one hf1, mul_zero] at h1
      have h2 : ENNReal.ofReal (max 0 (c r₂ * (1 - 1) + b r₂ * (1 - 1))) = 0 := by simp
      rw [nonpos_iff_eq_zero.mp h1, h2, add_zero]
      exact zero_le
    · rw [fDiv_bernoulliLaw_one_right_of_lt_one f hv.1 hv1]
      exact le_top
  · rw [fDiv_bernoulliLaw_of_mem_Ioo f hv ⟨hu0, hu1⟩,
      ofReal_u_mul_fDivIntegrand_eq_iSup hf hf1 hv.1 hu0,
      ofReal_u_mul_fDivIntegrand_eq_iSup hf hf1 (sub_nonneg.mpr hv.2) (sub_pos.mpr hu1)]
    exact add_le_add
      (le_iSup (fun r : {q : ℚ // (0 : ℝ) < q} ↦ ENNReal.ofReal (max 0 (c r * u + b r * v))) r₁)
      (le_iSup (fun r : {q : ℚ // (0 : ℝ) < q} ↦
        ENNReal.ofReal (max 0 (c r * (1 - u) + b r * (1 - v)))) r₂)

private lemma lintegral_eq_top_of_integral_pos_of_integral_eq_zero [MeasurableSpace 𝓜]
    {μ : Measure 𝓜} {u v : 𝓜 → ℝ} {g : 𝓜 → ℝ≥0∞}
    (hu_nn : ∀ M, 0 ≤ u M) (hv_nn : ∀ M, 0 ≤ v M)
    (hu_meas : Measurable u) (hv_int : Integrable v μ)
    (hu_pos : 0 < ∫ M, u M ∂μ) (hv_zero : ∫ M, v M ∂μ = 0)
    (hg_top : ∀ M, 0 < u M → v M = 0 → g M = ⊤) :
    ∫⁻ M, g M ∂μ = ⊤ := by
  have hv_ae : v =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hv_nn hv_int).mp hv_zero
  set A : Set 𝓜 := {M : 𝓜 | 0 < u M}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hu_meas
  have hμA : μ A ≠ 0 := by
    intro h0
    have hu_ae0 : u =ᵐ[μ] 0 := by
      have hcompl : ∀ᵐ M ∂μ, M ∉ A := ae_iff.mpr (by simpa using h0)
      filter_upwards [hcompl] with M hM
      exact le_antisymm (not_lt.mp hM) (hu_nn M)
    have hint0 : ∫ M, u M ∂μ = 0 := by
      rw [integral_congr_ae hu_ae0]
      simp
    exact hu_pos.ne' hint0
  have hae_le : A.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) ≤ᵐ[μ] g := by
    classical
    filter_upwards [hv_ae] with M hM
    by_cases hMA : M ∈ A
    · rw [indicator_of_mem hMA, hg_top M hMA hM]
    · rw [indicator_of_notMem hMA]
      exact zero_le
  have htop_le : ⊤ ≤ ∫⁻ M, g M ∂μ := by
    calc
      (⊤ : ℝ≥0∞) = ⊤ * μ A := (ENNReal.top_mul hμA).symm
      _ = ∫⁻ M, A.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) M ∂μ := by
          rw [lintegral_indicator hA, setLIntegral_const]
      _ ≤ ∫⁻ M, g M ∂μ := lintegral_mono_ae hae_le
  exact top_unique htop_le

/-- Prior-averaged binary $f$-divergence Jensen bound: for any probability measure `μ : Measure 𝓜`,
convex generator `f` on `(0, ∞)` with `f 1 = 0`, and measurable functions `pF, qF : 𝓜 → [0, 1]`,
`D_f(\mathrm{Bern}(\int pF\,d\mu) \Vert \mathrm{Bern}(\int qF\,d\mu)) \le`
`\int^{-} M, D_f(\mathrm{Bern}(pF(M)) \Vert \mathrm{Bern}(qF(M)))\,d\mu`. -/
theorem fDiv_bernoulliLaw_integral_le [MeasurableSpace 𝓜] (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {pF qF : 𝓜 → ℝ} (hpF : ∀ M, pF M ∈ Icc (0 : ℝ) 1) (hqF : ∀ M, qF M ∈ Icc (0 : ℝ) 1)
    (hp_meas : Measurable pF) (hq_meas : Measurable qF) :
    fDiv f (bernoulliLaw (∫ M, pF M ∂μ)) (bernoulliLaw (∫ M, qF M ∂μ)) ≤
      ∫⁻ M, fDiv f (bernoulliLaw (pF M)) (bernoulliLaw (qF M)) ∂μ := by
  have hp_int : Integrable pF μ :=
    (integrable_const (1 : ℝ)).mono' hp_meas.aestronglyMeasurable
      (ae_of_all _ fun M ↦ by rw [Real.norm_of_nonneg (hpF M).1]; exact (hpF M).2)
  have hq_int : Integrable qF μ :=
    (integrable_const (1 : ℝ)).mono' hq_meas.aestronglyMeasurable
      (ae_of_all _ fun M ↦ by rw [Real.norm_of_nonneg (hqF M).1]; exact (hqF M).2)
  set p := ∫ M, pF M ∂μ
  set q := ∫ M, qF M ∂μ
  have hp_Icc : p ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun M ↦ (hpF M).1, ?_⟩
    calc
      p ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hp_int (integrable_const 1) fun M ↦ (hpF M).2
      _ = 1 := by simp
  have hq_Icc : q ∈ Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg fun M ↦ (hqF M).1, ?_⟩
    calc
      q ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hq_int (integrable_const 1) fun M ↦ (hqF M).2
      _ = 1 := by simp
  rcases hq_Icc.1.eq_or_lt with hq0 | hq_pos
  · rcases hp_Icc.1.eq_or_lt with hp0 | hp_pos
    · rw [← hp0, ← hq0, fDiv_self hf1]
      exact zero_le
    · rw [lintegral_eq_top_of_integral_pos_of_integral_eq_zero
        (fun M ↦ (hpF M).1) (fun M ↦ (hqF M).1) hp_meas hq_int hp_pos hq0.symm
        (fun M hMp hMq ↦ by
          rw [hMq]
          exact fDiv_bernoulliLaw_zero_right_of_pos f hMp (hpF M).2)]
      exact le_top
  rcases hq_Icc.2.eq_or_lt with hq1 | hq_lt1
  · rcases hp_Icc.2.eq_or_lt with hp1 | hp_lt1
    · rw [hp1, hq1, fDiv_self hf1]
      exact zero_le
    · have hu_pos : 0 < ∫ M, (1 - pF M) ∂μ := by
        rw [integral_sub (integrable_const 1) hp_int, integral_const, probReal_univ, smul_eq_mul,
          mul_one]
        exact sub_pos.mpr hp_lt1
      have hv_zero : ∫ M, (1 - qF M) ∂μ = 0 := by
        rw [integral_sub (integrable_const 1) hq_int, integral_const, probReal_univ, smul_eq_mul,
          mul_one]
        change 1 - q = 0
        linarith
      rw [lintegral_eq_top_of_integral_pos_of_integral_eq_zero
        (fun M ↦ sub_nonneg.mpr (hpF M).2) (fun M ↦ sub_nonneg.mpr (hqF M).2)
        (measurable_const.sub hp_meas) ((integrable_const 1).sub hq_int) hu_pos hv_zero
        (fun M _ hMq ↦ by
          have hqM1 : qF M = 1 := by linarith
          rw [hqM1]
          exact fDiv_bernoulliLaw_one_right_of_lt_one f (hpF M).1 (by linarith))]
      exact le_top
  · set a := fDivSubgrad f
    let b := fun r : {q : ℚ // (0 : ℝ) < q} ↦ fDivRightSlope f a r
    let c := fun r : {q : ℚ // (0 : ℝ) < q} ↦ f r - a * ((r : ℝ) - 1) - b r * r
    have : Nonempty {q : ℚ // (0 : ℝ) < q} := ⟨⟨1, by norm_num⟩⟩
    rw [fDiv_bernoulliLaw_of_mem_Ioo f hp_Icc ⟨hq_pos, hq_lt1⟩,
      ofReal_u_mul_fDivIntegrand_eq_iSup hf hf1 hp_Icc.1 hq_pos,
      ofReal_u_mul_fDivIntegrand_eq_iSup hf hf1 (sub_nonneg.mpr hp_Icc.2) (sub_pos.mpr hq_lt1)]
    refine ENNReal.iSup_add_iSup_le fun r₁ r₂ ↦ ?_
    let g₁ : 𝓜 → ℝ := fun M ↦ c r₁ * qF M + b r₁ * pF M
    let g₂ : 𝓜 → ℝ := fun M ↦ c r₂ * (1 - qF M) + b r₂ * (1 - pF M)
    have h1q_int : Integrable (fun M ↦ 1 - qF M) μ := (integrable_const (1 : ℝ)).sub hq_int
    have h1p_int : Integrable (fun M ↦ 1 - pF M) μ := (integrable_const (1 : ℝ)).sub hp_int
    have hg₁_meas : Measurable g₁ :=
      (hq_meas.const_mul (c r₁)).add (hp_meas.const_mul (b r₁))
    have hg₁_int : Integrable g₁ μ :=
      (hq_int.const_mul (c r₁)).add (hp_int.const_mul (b r₁))
    have hg₂_int : Integrable g₂ μ :=
      (h1q_int.const_mul (c r₂)).add (h1p_int.const_mul (b r₂))
    have hg₁_max_int : Integrable (fun M ↦ max 0 (g₁ M)) μ :=
      (integrable_const (0 : ℝ)).sup hg₁_int
    have hg₂_max_int : Integrable (fun M ↦ max 0 (g₂ M)) μ :=
      (integrable_const (0 : ℝ)).sup hg₂_int
    have h_int₁ : c r₁ * q + b r₁ * p = ∫ M, g₁ M ∂μ := by
      dsimp [g₁, p, q]
      rw [integral_add (hq_int.const_mul (c r₁)) (hp_int.const_mul (b r₁)),
        integral_const_mul, integral_const_mul]
    have h_int₂ : c r₂ * (1 - q) + b r₂ * (1 - p) = ∫ M, g₂ M ∂μ := by
      have h_sub_q : ∫ M, (1 - qF M) ∂μ = 1 - q := by
        rw [integral_sub (integrable_const 1) hq_int, integral_const, probReal_univ, smul_eq_mul,
          mul_one]
      have h_sub_p : ∫ M, (1 - pF M) ∂μ = 1 - p := by
        rw [integral_sub (integrable_const 1) hp_int, integral_const, probReal_univ, smul_eq_mul,
          mul_one]
      change c r₂ * (1 - q) + b r₂ * (1 - p) =
        ∫ M, (c r₂ * (1 - qF M) + b r₂ * (1 - pF M)) ∂μ
      rw [integral_add (h1q_int.const_mul (c r₂)) (h1p_int.const_mul (b r₂)),
        integral_const_mul, integral_const_mul, h_sub_q, h_sub_p]
    have h_le₁ : ENNReal.ofReal (max 0 (c r₁ * q + b r₁ * p)) ≤
        ∫⁻ M, ENNReal.ofReal (max 0 (g₁ M)) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg₁_max_int (ae_of_all _ fun _ ↦ le_max_left 0 _),
        h_int₁]
      refine ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
      · exact integral_nonneg fun _ ↦ le_max_left 0 _
      · exact integral_mono hg₁_int hg₁_max_int fun _ ↦ le_max_right 0 _
    have h_le₂ : ENNReal.ofReal (max 0 (c r₂ * (1 - q) + b r₂ * (1 - p))) ≤
        ∫⁻ M, ENNReal.ofReal (max 0 (g₂ M)) ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg₂_max_int (ae_of_all _ fun _ ↦ le_max_left 0 _),
        h_int₂]
      refine ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
      · exact integral_nonneg fun _ ↦ le_max_left 0 _
      · exact integral_mono hg₂_int hg₂_max_int fun _ ↦ le_max_right 0 _
    have hm₁ : Measurable (fun M ↦ ENNReal.ofReal (max 0 (g₁ M))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.max hg₁_meas)
    calc
      ENNReal.ofReal (max 0 (c r₁ * q + b r₁ * p)) +
          ENNReal.ofReal (max 0 (c r₂ * (1 - q) + b r₂ * (1 - p)))
        ≤ (∫⁻ M, ENNReal.ofReal (max 0 (g₁ M)) ∂μ) +
            ∫⁻ M, ENNReal.ofReal (max 0 (g₂ M)) ∂μ := add_le_add h_le₁ h_le₂
      _ = ∫⁻ M, (ENNReal.ofReal (max 0 (g₁ M)) + ENNReal.ofReal (max 0 (g₂ M))) ∂μ :=
          (lintegral_add_left hm₁ _).symm
      _ ≤ ∫⁻ M, fDiv f (bernoulliLaw (pF M)) (bernoulliLaw (qF M)) ∂μ := by
          refine lintegral_mono fun M ↦ ?_
          exact affine_pair_le_fDiv_bernoulliLaw hf hf1 (hpF M) (hqF M) r₁ r₂

end Papers.arxiv_2606_23096
