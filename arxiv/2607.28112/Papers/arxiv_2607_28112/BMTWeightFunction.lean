module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Braun–Meise–Taylor Weight Functions and Legendre–Fenchel–Young Conjugate

This module formalizes normalized Braun–Meise–Taylor (BMT) weight functions `ω : ℝ → ℝ`, their
structural conditions `(ω₀)`, `(ω₁)`, `(ω₃)`, `(ω₄)`, `(ω₆)`, `(ω_nq)`, the class `𝒲₀`, Gevrey
weights, and the Legendre–Fenchel–Young conjugate `φ*_ω` of `φ_ω(y) = ω(e^y)` with convexity,
monotonicity, biconjugate duality `φ**_ω = φ_ω`, superlinearity, and slope monotonicity.

## Main declarations

* `Papers.arxiv_2607_28112.HasOmega0`, `HasOmega1`, `HasOmega3`, `HasOmega4`, `HasOmega6`,
  `HasOmegaNQ`, `IsBMTWeight`: BMT weight conditions and class `𝒲₀`.
* `Papers.arxiv_2607_28112.gevreyWeightFun`, `normGevreyBMT`: Gevrey weights `t ↦ t^(1/s)` and
  normalized Gevrey BMT weights `t ↦ max 0 (t^(1/s) - 1)`.
* `Papers.arxiv_2607_28112.expPullback`, `bmtConjugate`: exponential pullback `φ_ω` and
  conjugate `φ*_ω`, with biconjugate `φ**_ω = φ_ω`, convexity, monotonicity, `x / φ*_ω(x) → 0`,
  and slope monotonicity.

## Source correspondence

- `Convolvedweights.tex`:
  - Section 2.5 (Eq. (2.15)): `HasOmega0`, `HasOmega1`,
    `HasOmega3`, `HasOmega4`, `HasOmega6`, `HasOmegaNQ`, `IsBMTWeight`, `gevreyWeightFun`,
    `normGevreyBMT`, `expPullback`, `bmtConjugate`, `bmtConjugate_biconjugate`,
    `tendsto_div_bmtConjugate`, `monotoneOn_expPullback_div`, `monotoneOn_bmtConjugate_div`.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter MeasureTheory Set
open scoped Topology

/-! ### Braun–Meise–Taylor Weight Function Axioms -/

/-- Basic normalized weight condition `(ω₀)`: `ω` is nonnegative, continuous, non-decreasing on
`[0, ∞)`, vanishes on `[0, 1]`, and tends to `+∞` as `t → +∞`. -/
def HasOmega0 (ω : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ ω t) ∧ ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ω t = 0) ∧ Tendsto ω atTop atTop

theorem hasOmega0_def (ω : ℝ → ℝ) :
    HasOmega0 ω = ((∀ t ≥ 0, 0 ≤ ω t) ∧ ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ω t = 0) ∧ Tendsto ω atTop atTop) := by rfl

@[simp, grind =]
theorem hasOmega0_iff {ω : ℝ → ℝ} : HasOmega0 ω ↔ (∀ t ≥ 0, 0 ≤ ω t) ∧
    ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ω t = 0) ∧
      Tendsto ω atTop atTop := Iff.rfl

theorem HasOmega0.nonneg {ω : ℝ → ℝ} (h : HasOmega0 ω) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t :=
  (hasOmega0_iff.mp h).1 t ht
theorem HasOmega0.continuousOn {ω : ℝ → ℝ} (h : HasOmega0 ω) : ContinuousOn ω (Ici 0) :=
  (hasOmega0_iff.mp h).2.1
theorem HasOmega0.monotoneOn {ω : ℝ → ℝ} (h : HasOmega0 ω) : MonotoneOn ω (Ici 0) :=
  (hasOmega0_iff.mp h).2.2.1
theorem HasOmega0.eq_zero_of_mem_Icc {ω : ℝ → ℝ} (h : HasOmega0 ω) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ω t = 0 := (hasOmega0_iff.mp h).2.2.2.1 t ht
theorem HasOmega0.tendsto_atTop {ω : ℝ → ℝ} (h : HasOmega0 ω) : Tendsto ω atTop atTop :=
  (hasOmega0_iff.mp h).2.2.2.2
theorem HasOmega0.apply_zero {ω : ℝ → ℝ} (h : HasOmega0 ω) : ω 0 = 0 :=
  h.eq_zero_of_mem_Icc ⟨le_rfl, zero_le_one⟩
theorem HasOmega0.apply_one {ω : ℝ → ℝ} (h : HasOmega0 ω) : ω 1 = 0 :=
  h.eq_zero_of_mem_Icc ⟨zero_le_one, le_rfl⟩

/-- Condition `(ω₁)`: `∃ L ≥ 1, ∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L`. -/
def HasOmega1 (ω : ℝ → ℝ) : Prop := ∃ L ≥ (1 : ℝ), ∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L
theorem hasOmega1_def (ω : ℝ → ℝ) :
    HasOmega1 ω = (∃ L ≥ (1 : ℝ), ∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L) := by rfl
@[simp, grind =] theorem hasOmega1_iff {ω : ℝ → ℝ} :
    HasOmega1 ω ↔ ∃ L ≥ (1 : ℝ), ∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L := Iff.rfl

/-- Asymptotic-to-global bound transfer for monotone functions relative to growing weights. -/
theorem eventually_le_iff_global_bound {σ τ : ℝ → ℝ} (hσ_nonneg : ∀ t ≥ 0, 0 ≤ σ t)
    (hσ_top : Tendsto σ atTop atTop) (hτ_mono : MonotoneOn τ (Ici 0)) :
    (∃ C ≥ (1 : ℝ), ∀ᶠ t in atTop, τ t ≤ C * σ t) ↔
      ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, τ t ≤ C * σ t + C := by
  refine ⟨fun ⟨C, hC, hev⟩ ↦ ?_, fun ⟨C, hC, hbound⟩ ↦ ⟨2 * C, by linarith, ?_⟩⟩
  · rcases eventually_atTop.mp hev with ⟨T, hT⟩
    refine ⟨max C (τ (max T 0)), le_trans hC (le_max_left _ _), fun t ht ↦ ?_⟩
    by_cases htT : max T 0 ≤ t
    · have h1 := hT t (le_trans (le_max_left T 0) htT)
      nlinarith [hσ_nonneg t ht, le_max_left C (τ (max T 0))]
    · push Not at htT
      have h1 := hτ_mono ht (le_max_right T 0) htT.le
      have h2 := le_max_right C (τ (max T 0))
      have h3 := mul_nonneg (le_trans (by linarith) (le_max_left C (τ (max T 0)))) (hσ_nonneg t ht)
      linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ), hσ_top.eventually_ge_atTop 1] with t ht h1
    nlinarith [hbound t ht]

/-- Under `(ω₀)`, `(ω₁)` is equivalent to `ω (2 * t) = O(ω t)` as `t → +∞`. -/
theorem hasOmega1_iff_eventually_le {ω : ℝ → ℝ} (hω : HasOmega0 ω) :
    HasOmega1 ω ↔ ∃ C ≥ (1 : ℝ), ∀ᶠ t in atTop, ω (2 * t) ≤ C * ω t :=
  (eventually_le_iff_global_bound (fun _ ht ↦ hω.nonneg ht) hω.tendsto_atTop
    fun _ hx _ hy hxy ↦ hω.monotoneOn (mul_nonneg zero_le_two hx)
      (mul_nonneg zero_le_two hy) (by linarith)).symm

/-- Condition `(ω₃)`: `ω` is eventually positive and `Real.log t = o(ω t)` as `t → +∞`. -/
def HasOmega3 (ω : ℝ → ℝ) : Prop :=
  (∀ᶠ t in atTop, 0 < ω t) ∧ Tendsto (fun t : ℝ ↦ Real.log t / ω t) atTop (𝓝 0)
theorem hasOmega3_def (ω : ℝ → ℝ) :
    HasOmega3 ω = ((∀ᶠ t in atTop, 0 < ω t) ∧
      Tendsto (fun t : ℝ ↦ Real.log t / ω t) atTop (𝓝 0)) := by rfl
@[simp, grind =] theorem hasOmega3_iff {ω : ℝ → ℝ} :
    HasOmega3 ω ↔ (∀ᶠ t in atTop, 0 < ω t) ∧
      Tendsto (fun t : ℝ ↦ Real.log t / ω t) atTop (𝓝 0) := Iff.rfl

theorem HasOmega3.eventually_pos {ω : ℝ → ℝ} (h : HasOmega3 ω) : ∀ᶠ t in atTop, 0 < ω t :=
  (hasOmega3_iff.mp h).1

theorem HasOmega3.tendsto_div_nhds_zero {ω : ℝ → ℝ} (h : HasOmega3 ω) :
    Tendsto (fun t : ℝ ↦ Real.log t / ω t) atTop (𝓝 0) :=
  (hasOmega3_iff.mp h).2

/-- Condition `(ω₃)` unconditionally implies `Real.log t ≤ c * ω t` eventually for all `c > 0`. -/
theorem HasOmega3.eventually_le {ω : ℝ → ℝ} (h : HasOmega3 ω) :
    ∀ c > (0 : ℝ), ∀ᶠ t in atTop, Real.log t ≤ c * ω t := by
  intro c hc
  rcases (Metric.tendsto_atTop.mp h.tendsto_div_nhds_zero) c hc with ⟨T, hT⟩
  filter_upwards [eventually_ge_atTop T, h.eventually_pos] with t ht hpos
  have hdist : |Real.log t / ω t| < c := by simpa [Real.dist_eq, abs_div] using hT t ht
  exact (div_le_iff₀ hpos).mp ((le_abs_self _).trans hdist.le)

/-- Condition `(ω₃)` unconditionally implies `ω t → +∞` as `t → +∞`. -/
theorem HasOmega3.tendsto_atTop {ω : ℝ → ℝ} (h : HasOmega3 ω) : Tendsto ω atTop atTop :=
  tendsto_atTop_mono' atTop ((h.eventually_le 1 zero_lt_one).mono fun _ ht ↦ by linarith)
    Real.tendsto_log_atTop

/-- The identically zero function does not satisfy `(ω₃)`. -/
theorem not_hasOmega3_zero : ¬ HasOmega3 (fun _ : ℝ ↦ 0) := fun h ↦
  let ⟨_, ht⟩ := h.eventually_pos.exists
  lt_irrefl (0 : ℝ) ht

/-- Helper deducing `f t / g t → 0` from arbitrary linear upper bounds `f t ≤ (ε / 2) * g t`. -/
theorem tendsto_div_pos_of_forall_bound {f g : ℝ → ℝ} (hg_top : Tendsto g atTop atTop)
    (hf_ev : ∀ᶠ t in atTop, 0 ≤ f t)
    (hbound : ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t ≥ T, f t ≤ (ε / 2) * g t) :
    Tendsto (fun t : ℝ ↦ f t / g t) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  rcases hbound ε hε with ⟨T₀, hT₀⟩
  rcases eventually_atTop.mp (hf_ev.and (hg_top.eventually_gt_atTop 0)) with ⟨T₁, hT₁⟩
  refine ⟨max T₀ T₁, fun t ht ↦ ?_⟩
  rcases hT₁ t (le_trans (le_max_right _ _) ht) with ⟨hf0, hg0⟩
  have hle : f t / g t ≤ ε / 2 := (div_le_iff₀ hg0).mpr (hT₀ t (le_trans (le_max_left _ _) ht))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hf0 hg0.le)]; linarith

/-- For `ω t → +∞`, `(ω₃)` holds iff `∀ c > 0, ∀ᶠ t in atTop, Real.log t ≤ c * ω t`. -/
theorem hasOmega3_iff_forall_pos_eventually_le {ω : ℝ → ℝ} (hω : Tendsto ω atTop atTop) :
    HasOmega3 ω ↔ ∀ c > (0 : ℝ), ∀ᶠ t in atTop, Real.log t ≤ c * ω t :=
  ⟨fun h3 ↦ h3.eventually_le, fun h ↦ hasOmega3_iff.mpr
    ⟨hω.eventually_gt_atTop 0, tendsto_div_pos_of_forall_bound hω
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦ Real.log_nonneg ht) fun ε hε ↦
        eventually_atTop.mp (h (ε / 2) (half_pos hε))⟩⟩

/-- Rapid decay implied by `(ω₀)` and `(ω₃)`: for every `n ≥ 1`, there exists `t₀ > 0` such that
`Real.exp (-ω t) ≤ (t ^ n)⁻¹` for all `t ≥ t₀`. -/
theorem HasOmega0.exists_exp_neg_le_pow_inv {ω : ℝ → ℝ} (hω0 : HasOmega0 ω) (hω3 : HasOmega3 ω)
    {n : ℕ} (hn : 1 ≤ n) : ∃ t₀ > (0 : ℝ), ∀ t ≥ t₀, Real.exp (-ω t) ≤ (t ^ n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases eventually_atTop.mp ((hasOmega3_iff_forall_pos_eventually_le hω0.tendsto_atTop).mp hω3
    (n : ℝ)⁻¹ (inv_pos.mpr hn_pos)) with ⟨T, hT⟩
  refine ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T 1) ht)
  have hlog : (n : ℝ) * Real.log t ≤ ω t := by
    have := hT t (le_trans (le_max_left T 1) ht)
    rwa [inv_mul_eq_div, le_div_iff₀ hn_pos, mul_comm] at this
  have hpow : Real.exp (-((n : ℝ) * Real.log t)) = (t ^ n)⁻¹ := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht_pos n)]
  exact hpow ▸ Real.exp_le_exp.mpr (neg_le_neg hlog)

/-- Under `(ω₀)` and `(ω₃)`, `t ↦ Real.exp (-ω t)` is integrable on `[0, ∞)`. -/
theorem HasOmega0.integrableOn_exp_neg_Ici {ω : ℝ → ℝ} (hω0 : HasOmega0 ω) (hω3 : HasOmega3 ω) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-ω t)) (Ici 0) := by
  rcases hω0.exists_exp_neg_le_pow_inv hω3 (n := 2) (by decide) with ⟨t₀, ht₀, hbound⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-ω t)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn hω0.continuousOn.neg
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-ω t)) (Ioi t₀) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht₀).mono'
      ((hcont.mono (fun _ hx ↦ le_trans ht₀.le (le_of_lt hx))).aestronglyMeasurable
        measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _),
      show t ^ (-2 : ℝ) = (t ^ (2 : ℕ))⁻¹ by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (lt_trans ht₀ ht).le, Real.rpow_natCast]]
    exact hbound t ht.le
  rw [(Icc_union_Ioi_eq_Ici ht₀.le).symm]
  exact (hcont.mono Icc_subset_Ici_self).integrableOn_Icc.union hIoi

/-- Under `(ω₀)` and `(ω₃)`, `ξ ↦ Real.exp (-ω |ξ|)` is integrable on `ℝ`. -/
theorem HasOmega0.integrable_exp_neg_abs {ω : ℝ → ℝ} (hω0 : HasOmega0 ω) (hω3 : HasOmega3 ω) :
    Integrable (fun ξ : ℝ ↦ Real.exp (-ω |ξ|)) := by
  have hIci : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ω |ξ|)) (Ici 0) :=
    (hω0.integrableOn_exp_neg_Ici hω3).congr_fun (fun x hx ↦ by simp [abs_of_nonneg hx])
      measurableSet_Ici
  have hmap : Measure.map (Homeomorph.neg ℝ) (volume : Measure ℝ) = volume := by
    simp [Homeomorph.coe_neg]
  have hIic : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-ω |ξ|)) (Iic 0) := by
    rw [← hmap, (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def, neg_preimage, neg_Iic, neg_zero] using hIci
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hIic.union hIci

/-- Condition `(ω₄)`: `t ↦ ω (Real.exp t)` is convex on `ℝ`. -/
def HasOmega4 (ω : ℝ → ℝ) : Prop := ConvexOn ℝ univ (fun t : ℝ ↦ ω (Real.exp t))
theorem hasOmega4_def (ω : ℝ → ℝ) :
    HasOmega4 ω = ConvexOn ℝ univ (fun t : ℝ ↦ ω (Real.exp t)) := by rfl
@[simp, grind =] theorem hasOmega4_iff {ω : ℝ → ℝ} :
    HasOmega4 ω ↔ ConvexOn ℝ univ (fun t : ℝ ↦ ω (Real.exp t)) := Iff.rfl

/-- Condition `(ω₆)`: `∃ H ≥ 1, ∀ t ≥ 0, 2 * ω t ≤ ω (H * t) + H`. -/
def HasOmega6 (ω : ℝ → ℝ) : Prop := ∃ H ≥ (1 : ℝ), ∀ t ≥ 0, 2 * ω t ≤ ω (H * t) + H
theorem hasOmega6_def (ω : ℝ → ℝ) :
    HasOmega6 ω = (∃ H ≥ (1 : ℝ), ∀ t ≥ 0, 2 * ω t ≤ ω (H * t) + H) := by rfl
@[simp, grind =] theorem hasOmega6_iff {ω : ℝ → ℝ} :
    HasOmega6 ω ↔ ∃ H ≥ (1 : ℝ), ∀ t ≥ 0, 2 * ω t ≤ ω (H * t) + H := Iff.rfl

/-- Non-quasianalyticity condition `(ω_nq)`: `t ↦ ω t / t ^ 2` is integrable on `(1, ∞)`. -/
def HasOmegaNQ (ω : ℝ → ℝ) : Prop := IntegrableOn (fun t : ℝ ↦ ω t / t ^ 2) (Ioi 1)
theorem hasOmegaNQ_def (ω : ℝ → ℝ) :
    HasOmegaNQ ω = IntegrableOn (fun t : ℝ ↦ ω t / t ^ 2) (Ioi 1) := by rfl
@[simp, grind =] theorem hasOmegaNQ_iff {ω : ℝ → ℝ} :
    HasOmegaNQ ω ↔ IntegrableOn (fun t : ℝ ↦ ω t / t ^ 2) (Ioi 1) := Iff.rfl

/-- A non-quasianalytic weight satisfying `(ω₀)` satisfies `ω t = o(t)` as `t → +∞`. -/
theorem HasOmegaNQ.tendsto_div_id {ω : ℝ → ℝ} (hω0 : HasOmega0 ω) (hωnq : HasOmegaNQ ω) :
    Tendsto (fun t : ℝ ↦ ω t / t) atTop (𝓝 0) := by
  have htend : Tendsto (fun x : ℝ ↦ 4 * ∫ t in Ioi x, ω t / t ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (μ := volume) (f := fun t : ℝ ↦ ω t / t ^ 2)
      tendsto_id).const_mul 4
  refine squeeze_zero' (g := fun x : ℝ ↦ 4 * ∫ t in Ioi x, ω t / t ^ 2)
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ div_nonneg (hω0.nonneg hx.le) hx.le) ?_ htend
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hint := (hasOmegaNQ_iff.mp hωnq).mono_set (Ioi_subset_Ioi hx.le)
  have hsub1 : Ioc x (2 * x) ⊆ Ioi x := fun _ ht ↦ ht.1
  have hmono1 : ∫ _ in Ioc x (2 * x), ω x / (4 * x ^ 2) ≤ ∫ t in Ioc x (2 * x), ω t / t ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
      (hint.mono_set hsub1) measurableSet_Ioc fun t ht ↦
        le_trans (div_le_div_of_nonneg_left (hω0.nonneg hx0.le)
          (sq_pos_of_pos (lt_trans hx0 ht.1)) (by nlinarith [ht.1, ht.2]))
          (div_le_div_of_nonneg_right (hω0.monotoneOn hx0.le (le_trans hx0.le ht.1.le) ht.1.le)
            (sq_nonneg t))
  have hmono2 : ∫ t in Ioc x (2 * x), ω t / t ^ 2 ≤ ∫ t in Ioi x, ω t / t ^ 2 :=
    setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      div_nonneg (hω0.nonneg (le_trans hx0.le ht.le)) (sq_nonneg t))
      (Filter.EventuallySubset.of_subset hsub1)
  have hcalc : ∫ _ in Ioc x (2 * x), ω x / (4 * x ^ 2) = ω x / (4 * x) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    field_simp [hx0.ne']; ring
  have hcomb := hcalc ▸ le_trans hmono1 hmono2
  have hmul : 4 * (ω x / (4 * x)) = ω x / x := by field_simp [hx0.ne']
  linarith [mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 4)]

/-- The class `𝒲₀` of normalized BMT weight functions: `(ω₀) ∧ (ω₃) ∧ (ω₄)`. -/
def IsBMTWeight (ω : ℝ → ℝ) : Prop := HasOmega0 ω ∧ HasOmega3 ω ∧ HasOmega4 ω
theorem isBMTWeight_def (ω : ℝ → ℝ) :
    IsBMTWeight ω = (HasOmega0 ω ∧ HasOmega3 ω ∧ HasOmega4 ω) := by rfl
@[simp, grind =] theorem isBMTWeight_iff {ω : ℝ → ℝ} :
    IsBMTWeight ω ↔ HasOmega0 ω ∧ HasOmega3 ω ∧ HasOmega4 ω := Iff.rfl
theorem IsBMTWeight.hasOmega0 {ω : ℝ → ℝ} (h : IsBMTWeight ω) : HasOmega0 ω :=
  (isBMTWeight_iff.mp h).1
theorem IsBMTWeight.hasOmega3 {ω : ℝ → ℝ} (h : IsBMTWeight ω) : HasOmega3 ω :=
  (isBMTWeight_iff.mp h).2.1
theorem IsBMTWeight.hasOmega4 {ω : ℝ → ℝ} (h : IsBMTWeight ω) : HasOmega4 ω :=
  (isBMTWeight_iff.mp h).2.2

/-! ### Gevrey Weight Functions -/

/-- The Gevrey weight function `t ↦ t ^ (1 / s)` on `(0, ∞)` (extended by `0` on `(-∞, 0]`). -/
noncomputable def gevreyWeightFun (s : ℝ) (t : ℝ) : ℝ := if t ≤ 0 then 0 else t ^ (1 / s)
theorem gevreyWeightFun_def (s t : ℝ) :
    gevreyWeightFun s t = if t ≤ 0 then 0 else t ^ (1 / s) := by rfl
@[simp, grind =] theorem gevreyWeightFun_of_nonpos {s t : ℝ} (ht : t ≤ 0) :
    gevreyWeightFun s t = 0 := by rw [gevreyWeightFun_def]; exact ite_eq_left ht
@[simp, grind =] theorem gevreyWeightFun_of_pos {s t : ℝ} (ht : 0 < t) :
    gevreyWeightFun s t = t ^ (1 / s) := by
  rw [gevreyWeightFun_def]; exact ite_eq_right (not_le.mpr ht)

/-- Normalized Gevrey BMT weight `t ↦ max 0 (t ^ (1 / s) - 1)` on `[0, ∞)` (zero on `(-∞, 1]`). -/
noncomputable def normGevreyBMT (s : ℝ) (t : ℝ) : ℝ := if t ≤ 1 then 0 else t ^ (1 / s) - 1
theorem normGevreyBMT_def (s t : ℝ) :
    normGevreyBMT s t = if t ≤ 1 then 0 else t ^ (1 / s) - 1 := by rfl
@[simp, grind =] theorem normGevreyBMT_of_le_one {s t : ℝ} (ht : t ≤ 1) :
    normGevreyBMT s t = 0 := by rw [normGevreyBMT_def]; exact ite_eq_left ht
@[simp, grind =] theorem normGevreyBMT_of_one_lt {s t : ℝ} (ht : 1 < t) :
    normGevreyBMT s t = t ^ (1 / s) - 1 := by
  rw [normGevreyBMT_def]; exact ite_eq_right (not_le.mpr ht)

private lemma normGevreyBMT_eq_max {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    normGevreyBMT s t = max 0 (t ^ (1 / s) - 1) := by
  have hinv := (one_div_pos.mpr hs).le
  by_cases h1 : t ≤ 1
  · rw [normGevreyBMT_of_le_one h1, max_eq_left]
    linarith [Real.rpow_le_rpow ht h1 hinv, Real.one_rpow (1 / s)]
  · push Not at h1; rw [normGevreyBMT_of_one_lt h1, max_eq_right]
    linarith [Real.rpow_le_rpow zero_le_one h1.le hinv, Real.one_rpow (1 / s)]

/-- For every `s > 0`, `normGevreyBMT s` is a normalized BMT weight function in `𝒲₀`. -/
theorem isBMTWeight_normGevreyBMT {s : ℝ} (hs : 0 < s) : IsBMTWeight (normGevreyBMT s) := by
  have hinv : 0 < 1 / s := one_div_pos.mpr hs
  have htend_top : Tendsto (normGevreyBMT s) atTop atTop := by
    have hsub : Tendsto (fun t : ℝ ↦ t ^ (1 / s) + (-1 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop hinv).atTop_add tendsto_const_nhds
    refine hsub.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
    rw [normGevreyBMT_of_one_lt ht, sub_eq_add_neg]
  refine ⟨⟨fun t ht ↦ normGevreyBMT_eq_max hs ht ▸ le_max_left _ _,
    (ContinuousOn.sup continuousOn_const
      ((continuous_id.rpow_const fun _ ↦ Or.inr hinv.le).continuousOn.sub
        continuousOn_const)).congr (fun _ ht ↦ normGevreyBMT_eq_max hs ht),
    fun _ hx _ hy hxy ↦ by
      rw [normGevreyBMT_eq_max hs hx, normGevreyBMT_eq_max hs hy]
      exact max_le_max_left 0 (sub_le_sub_right (Real.rpow_le_rpow hx hxy hinv.le) 1),
    fun _ ht ↦ normGevreyBMT_of_le_one ht.2, htend_top⟩, ?_, ?_⟩
  · rw [hasOmega3_iff]
    refine ⟨htend_top.eventually_gt_atTop 0, ?_⟩
    have hlo : Tendsto (fun t : ℝ ↦ Real.log t / t ^ (1 / s)) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop hinv).tendsto_div_nhds_zero
    have hden : Tendsto (fun t : ℝ ↦ 1 - (t ^ (1 / s))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hinv))
    refine ((zero_div (1 : ℝ) ▸ hlo.div hden one_ne_zero :
        Tendsto (fun t : ℝ ↦ (Real.log t / t ^ (1 / s)) / (1 - (t ^ (1 / s))⁻¹))
          atTop (𝓝 0))).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have htp := (Real.rpow_pos_of_pos (lt_trans zero_lt_one ht) (1 / s)).ne'
    rw [normGevreyBMT_of_one_lt ht]; field_simp [htp]
  · rw [hasOmega4_iff]
    have hconv2 : ConvexOn ℝ univ (fun u : ℝ ↦ Real.exp (u / s) - 1) :=
      ((ConvexOn.comp_linearMap convexOn_exp (LinearMap.lsmul ℝ ℝ (1 / s))).sub
        (concaveOn_const 1 convex_univ)).congr (fun u _ ↦ by simp [div_eq_inv_mul])
    refine ((convexOn_const 0 convex_univ).sup hconv2).congr (fun u _ ↦ ?_)
    rw [normGevreyBMT_eq_max hs (Real.exp_pos u).le, ← Real.exp_mul, mul_one_div]; rfl

/-- For every `s > 0`, `normGevreyBMT s` satisfies `(ω₁)`. -/
theorem hasOmega1_normGevreyBMT {s : ℝ} (hs : 0 < s) : HasOmega1 (normGevreyBMT s) := by
  have hinv := (one_div_pos.mpr hs).le
  have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / s) := Real.one_le_rpow (by norm_num) hinv
  refine ⟨(2 : ℝ) ^ (1 / s), h2s, fun t ht ↦ ?_⟩
  rw [normGevreyBMT_eq_max hs (by linarith), normGevreyBMT_eq_max hs ht]
  refine max_le (by positivity) ?_
  rw [Real.mul_rpow (by norm_num) ht]
  nlinarith [le_max_right 0 (t ^ (1 / s) - 1), h2s]

/-- For every `s > 0`, `normGevreyBMT s` satisfies `(ω₆)`. -/
theorem hasOmega6_normGevreyBMT {s : ℝ} (hs : 0 < s) : HasOmega6 (normGevreyBMT s) := by
  have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.le
  refine ⟨(2 : ℝ) ^ s, h2s, fun t ht ↦ ?_⟩
  by_cases h1 : t ≤ 1
  · rw [normGevreyBMT_of_le_one h1, normGevreyBMT_eq_max hs (mul_nonneg (by linarith) ht)]
    linarith [le_max_left 0 (((2 : ℝ) ^ s * t) ^ (1 / s) - 1)]
  · push Not at h1
    rw [normGevreyBMT_of_one_lt h1, normGevreyBMT_of_one_lt (by nlinarith : 1 < (2 : ℝ) ^ s * t),
      Real.mul_rpow (by positivity) (le_trans zero_le_one h1.le), ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hs.ne', Real.rpow_one]
    linarith

/-- For `s > 0`, `normGevreyBMT s` is non-quasianalytic if and only if `1 < s`. -/
theorem hasOmegaNQ_normGevreyBMT_iff {s : ℝ} (hs : 0 < s) :
    HasOmegaNQ (normGevreyBMT s) ↔ 1 < s := by
  have heq : EqOn (fun t : ℝ ↦ normGevreyBMT s t / t ^ 2)
      (fun t : ℝ ↦ t ^ (1 / s - 2) - t ^ (-2 : ℝ)) (Ioi 1) := fun t ht ↦ by
    have ht0 := lt_trans zero_lt_one ht; dsimp only
    rw [normGevreyBMT_of_one_lt ht, sub_div, Real.rpow_sub ht0, Real.rpow_neg ht0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]; ring
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  rw [hasOmegaNQ_iff, integrableOn_congr_fun heq measurableSet_Ioi]
  refine ⟨fun h ↦ ?_, fun hs1 ↦
    (integrableOn_Ioi_rpow_of_lt (by linarith [(div_lt_one hs).mpr hs1]) zero_lt_one).sub h2⟩
  have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (1 / s - 2)) (Ioi 1) :=
    (h.add h2).congr_fun (fun t _ ↦ by simp [Pi.add_apply]) measurableSet_Ioi
  exact (div_lt_one hs).mp (by linarith [(integrableOn_Ioi_rpow_iff zero_lt_one).mp hpow])

/-! ### Legendre–Fenchel–Young Conjugate -/

/-- The exponential pullback `φ_ω(y) = ω (Real.exp y)`. -/
noncomputable def expPullback (ω : ℝ → ℝ) (y : ℝ) : ℝ := ω (Real.exp y)
theorem expPullback_def (ω : ℝ → ℝ) (y : ℝ) : expPullback ω y = ω (Real.exp y) := by rfl
@[simp, grind =] theorem expPullback_apply (ω : ℝ → ℝ) (y : ℝ) :
    expPullback ω y = ω (Real.exp y) := by rfl

/-- The Legendre–Fenchel–Young conjugate `φ*_ω(x) = sSup { x * y - φ_ω(y) | y ≥ 0 }`. -/
noncomputable def bmtConjugate (ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun y : ℝ ↦ x * y - expPullback ω y) '' Ici 0)
theorem bmtConjugate_def (ω : ℝ → ℝ) (x : ℝ) :
    bmtConjugate ω x = sSup ((fun y : ℝ ↦ x * y - expPullback ω y) '' Ici 0) := by rfl

theorem expPullback_eq_zero_of_nonpos {ω : ℝ → ℝ} (hω : HasOmega0 ω) {y : ℝ} (hy : y ≤ 0) :
    expPullback ω y = 0 := hω.eq_zero_of_mem_Icc ⟨(Real.exp_pos y).le, Real.exp_le_one_iff.mpr hy⟩
theorem expPullback_zero {ω : ℝ → ℝ} (hω : HasOmega0 ω) : expPullback ω 0 = 0 :=
  expPullback_eq_zero_of_nonpos hω le_rfl
theorem expPullback_nonneg {ω : ℝ → ℝ} (hω : HasOmega0 ω) (y : ℝ) : 0 ≤ expPullback ω y :=
  hω.nonneg (Real.exp_pos y).le
theorem monotone_expPullback {ω : ℝ → ℝ} (hω : HasOmega0 ω) : Monotone (expPullback ω) :=
  fun _ _ hxy ↦ hω.monotoneOn (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_le_exp.mpr hxy)

/-- For `ω ∈ 𝒲₀` and any `x : ℝ`, `{ x * y - φ_ω(y) | y ≥ 0 }` is bounded above. -/
theorem bddAbove_bmtConjugate_set {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (x : ℝ) :
    BddAbove ((fun y : ℝ ↦ x * y - expPullback ω y) '' Ici 0) := by
  let M : ℝ := max x 0 + 1
  have hM : 0 < M := by positivity
  rcases eventually_atTop.mp ((hasOmega3_iff_forall_pos_eventually_le
    hω.hasOmega0.tendsto_atTop).mp hω.hasOmega3 M⁻¹ (inv_pos.mpr hM)) with ⟨T, hT⟩
  refine ⟨M * max (Real.log (max T 1)) 0, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyY : max (Real.log (max T 1)) 0 ≤ y
  · have hexp_ge : max T 1 ≤ Real.exp y := by
      simpa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right T 1))] using
        Real.exp_le_exp.mpr (le_trans (le_max_left _ _) hyY)
    have hbound := hT (Real.exp y) (le_trans (le_max_left T 1) hexp_ge)
    rw [Real.log_exp] at hbound
    have hMy : M * y ≤ expPullback ω y := by
      rwa [inv_mul_eq_div, le_div_iff₀ hM, mul_comm] at hbound
    have hxy := mul_le_mul_of_nonneg_right
      (le_trans (le_max_left x 0) (by linarith : max x 0 ≤ M)) hy
    linarith [mul_nonneg hM.le (le_max_right (Real.log (max T 1)) 0)]
  · push Not at hyY
    have hxy := mul_le_mul (le_trans (le_max_left x 0) (by linarith : max x 0 ≤ M))
      hyY.le hy hM.le
    linarith [expPullback_nonneg hω.hasOmega0 y]

private lemma bmtConjugate_nonempty (ω : ℝ → ℝ) (x : ℝ) :
    ((fun y : ℝ ↦ x * y - expPullback ω y) '' Ici 0).Nonempty :=
  ⟨x * 0 - expPullback ω 0, 0, mem_Ici.mpr le_rfl, rfl⟩

/-- Every `y ≥ 0` satisfies `x * y - φ_ω(y) ≤ φ*_ω(x)`. -/
theorem le_bmtConjugate {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    x * y - expPullback ω y ≤ bmtConjugate ω x := by
  rw [bmtConjugate_def]
  exact le_csSup (bddAbove_bmtConjugate_set hω x) ⟨y, hy, rfl⟩

/-- For `ω ∈ 𝒲₀` and `x ≥ 0`, extending the supremum defining `φ*_ω(x)` from `[0, ∞)` to `ℝ` does
not change its value. -/
theorem bmtConjugate_eq_sSup_univ {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {x : ℝ} (hx : 0 ≤ x) :
    bmtConjugate ω x = sSup (range fun y : ℝ ↦ x * y - expPullback ω y) := by
  have hle : ∀ y : ℝ, x * y - expPullback ω y ≤ bmtConjugate ω x := fun y ↦ by
    by_cases hy : 0 ≤ y
    · exact le_bmtConjugate hω x hy
    · push Not at hy; rw [expPullback_eq_zero_of_nonpos hω.hasOmega0 hy.le, sub_zero]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx hy.le)
        (by simpa [hω.hasOmega0.apply_one] using le_bmtConjugate hω x le_rfl)
  rw [bmtConjugate_def]
  exact le_antisymm
    (csSup_le_csSup ⟨bmtConjugate ω x, by rintro _ ⟨y, rfl⟩; exact hle y⟩
      (bmtConjugate_nonempty ω x) (image_subset_range _ _))
    (csSup_le (range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact hle y))

/-- For `ω ∈ 𝒲₀`, `φ*_ω(x) ≥ 0` for all `x : ℝ`. -/
theorem bmtConjugate_nonneg {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (x : ℝ) : 0 ≤ bmtConjugate ω x := by
  simpa [hω.hasOmega0.apply_one] using le_bmtConjugate hω x le_rfl

/-- For `ω ∈ 𝒲₀`, `φ*_ω(0) = 0`. -/
theorem bmtConjugate_zero {ω : ℝ → ℝ} (hω : IsBMTWeight ω) : bmtConjugate ω 0 = 0 := by
  refine le_antisymm ?_ (bmtConjugate_nonneg hω 0)
  rw [bmtConjugate_def]
  refine csSup_le (bmtConjugate_nonempty ω 0) ?_
  rintro _ ⟨y, _, rfl⟩
  simpa [zero_mul, zero_sub, neg_nonpos] using expPullback_nonneg hω.hasOmega0 y

/-- For `ω ∈ 𝒲₀`, `φ*_ω(x) → +∞` as `x → +∞`. -/
theorem tendsto_bmtConjugate_atTop {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    Tendsto (bmtConjugate ω) atTop atTop :=
  tendsto_atTop_mono (fun x ↦ by simpa only [mul_one] using le_bmtConjugate hω x zero_le_one)
    (by simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-expPullback ω 1) tendsto_id)

/-- For `ω ∈ 𝒲₀`, `φ*_ω` is convex on `[0, ∞)`. -/
theorem convexOn_bmtConjugate {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    ConvexOn ℝ (Ici 0) (bmtConjugate ω) := by
  refine ⟨convex_Ici 0, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [bmtConjugate_def]
  refine csSup_le (bmtConjugate_nonempty ω (a * x₁ + b * x₂)) ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 := le_bmtConjugate hω x₁ hy
  have h2 := le_bmtConjugate hω x₂ hy
  have hcomb : (a * x₁ + b * x₂) * y - expPullback ω y =
      a * (x₁ * y - expPullback ω y) + b * (x₂ * y - expPullback ω y) := by
    calc (a * x₁ + b * x₂) * y - expPullback ω y
        = (a * x₁ + b * x₂) * y - (a + b) * expPullback ω y := by rw [hab, one_mul]
    _ = a * (x₁ * y - expPullback ω y) + b * (x₂ * y - expPullback ω y) := by ring
  dsimp only; rw [hcomb]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- For `ω ∈ 𝒲₀`, `φ*_ω` is non-decreasing on `[0, ∞)`. -/
theorem monotoneOn_bmtConjugate {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    MonotoneOn (bmtConjugate ω) (Ici 0) := fun x₁ _ x₂ _ hle ↦ by
  rw [bmtConjugate_def]
  refine csSup_le (bmtConjugate_nonempty ω x₁) fun _ ⟨y, hy, hEq⟩ ↦ ?_
  exact hEq ▸ le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hle hy) _)
    (le_bmtConjugate hω x₂ hy)

/-- For `ω ∈ 𝒲₀` and any `y : ℝ`, `{ x * y - φ*_ω(x) | x ≥ 0 }` is bounded above. -/
theorem bddAbove_bmtBiconjugate_set {ω : ℝ → ℝ} (hω : IsBMTWeight ω) (y : ℝ) :
    BddAbove ((fun x : ℝ ↦ x * y - bmtConjugate ω x) '' Ici 0) := by
  by_cases hy : 0 ≤ y
  · refine ⟨expPullback ω y, ?_⟩; rintro _ ⟨x, _, rfl⟩
    linarith [le_bmtConjugate hω x hy]
  · push Not at hy; refine ⟨0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    linarith [mul_nonpos_of_nonneg_of_nonpos hx hy.le, bmtConjugate_nonneg hω x]

/-- Biconjugate identity `φ**_ω = φ_ω`: for `ω ∈ 𝒲₀` and `y ≥ 0`,
`sSup { x * y - φ*_ω(x) | x ≥ 0 } = φ_ω(y)`. -/
theorem bmtConjugate_biconjugate {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {y : ℝ} (hy : 0 ≤ y) :
    sSup ((fun x : ℝ ↦ x * y - bmtConjugate ω x) '' Ici 0) = expPullback ω y := by
  refine le_antisymm (csSup_le ⟨0 * y - bmtConjugate ω 0, 0, mem_Ici.mpr le_rfl, rfl⟩
    fun _ ⟨x, _, hEq⟩ ↦ by
      have hsup : x * y - expPullback ω y ≤ bmtConjugate ω x := le_bmtConjugate hω x hy
      rw [← hEq]; linarith) ?_
  let S : Set ℝ := (fun z : ℝ ↦ (expPullback ω z - expPullback ω y) / (z - y)) '' Ioi y
  have hSne : S.Nonempty := ⟨_, y + 1, lt_add_one y, rfl⟩
  have hSbb : BddBelow S := ⟨0, by
    rintro _ ⟨z, hz, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (monotone_expPullback hω.hasOmega0 hz.le))
      (sub_pos.mpr hz).le⟩
  let s : ℝ := sInf S
  have hs0 : 0 ≤ s := le_csInf hSne fun _ ⟨z, hz, hEq⟩ ↦ hEq ▸ div_nonneg
    (sub_nonneg.mpr (monotone_expPullback hω.hasOmega0 hz.le)) (sub_pos.mpr hz).le
  have hconj_le : bmtConjugate ω s ≤ s * y - expPullback ω y := by
    rw [bmtConjugate_def]
    refine csSup_le (bmtConjugate_nonempty ω s) ?_; rintro _ ⟨z, _, rfl⟩
    rcases lt_trichotomy z y with hzy | rfl | hyz
    · have hslope : (expPullback ω y - expPullback ω z) / (y - z) ≤ s := le_csInf hSne
        fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ hω.hasOmega4.slope_mono_adjacent (mem_univ z) (mem_univ w)
          hzy hw
      linarith [(div_le_iff₀ (sub_pos.mpr hzy)).mp hslope]
    · exact le_rfl
    · have hslope : s ≤ (expPullback ω z - expPullback ω y) / (z - y) :=
        csInf_le hSbb ⟨z, hyz, rfl⟩
      linarith [(le_div_iff₀ (sub_pos.mpr hyz)).mp hslope]
  exact le_trans (by linarith) (le_csSup (bddAbove_bmtBiconjugate_set hω y) ⟨s, hs0, rfl⟩)

/-- For `ω ∈ 𝒲₀`, `x / φ*_ω(x) → 0` as `x → +∞`. -/
theorem tendsto_div_bmtConjugate {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    Tendsto (fun x : ℝ ↦ x / bmtConjugate ω x) atTop (𝓝 0) := by
  refine tendsto_div_pos_of_forall_bound (tendsto_bmtConjugate_atTop hω)
    (eventually_ge_atTop (0 : ℝ)) fun ε hε ↦ ⟨ε / 2 * expPullback ω (4 / ε), fun x hx ↦ ?_⟩
  have hlow : x * (4 / ε) - expPullback ω (4 / ε) ≤ bmtConjugate ω x :=
    le_bmtConjugate hω x (div_nonneg (by norm_num) hε.le)
  have hexp : expPullback ω (4 / ε) ≤ 2 / ε * x := by
    have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 / ε)
    have hl : 2 / ε * (ε / 2 * expPullback ω (4 / ε)) = expPullback ω (4 / ε) := by
      field_simp [hε.ne']
    linarith
  have hdiv : 2 / ε * x ≤ bmtConjugate ω x := by
    have hxy : x * (4 / ε) = 2 / ε * x + 2 / ε * x := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (half_pos hε).le
  have hl : ε / 2 * (2 / ε * x) = x := by field_simp [hε.ne']
  linarith

/-- For `ω ∈ 𝒲₀`, `x ↦ φ_ω(x) / x` is non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_expPullback_div {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    MonotoneOn (fun x : ℝ ↦ expPullback ω x / x) (Ioi 0) := fun _ hx _ hy hxy ↦ by
  simpa [expPullback_apply, hω.hasOmega0.apply_one] using
    hω.hasOmega4.secant_mono (mem_univ 0) (mem_univ _) (mem_univ _) (ne_of_gt hx) (ne_of_gt hy) hxy

/-- For `ω ∈ 𝒲₀`, `x ↦ φ*_ω(x) / x` is non-decreasing on `(0, ∞)`. -/
theorem monotoneOn_bmtConjugate_div {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    MonotoneOn (fun x : ℝ ↦ bmtConjugate ω x / x) (Ioi 0) := fun _ hx _ hy hxy ↦ by
  simpa [bmtConjugate_zero hω] using (convexOn_bmtConjugate hω).secant_mono
    (mem_Ici.mpr le_rfl) (le_of_lt hx) (le_of_lt hy) (ne_of_gt hx) (ne_of_gt hy) hxy

end Papers.arxiv_2607_28112

end
