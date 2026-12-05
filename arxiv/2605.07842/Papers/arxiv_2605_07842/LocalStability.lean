module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.Uniqueness

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# `L^p` Gaussian Shift-Invariant Spaces, Stability Norms, and Local STLCT Stability

This module formalizes the `L^p` Gaussian shift-invariant spaces (`1 ≤ p ≤ ∞`) from Subsection 2.2
and the stability norms and local phase-retrieval stability estimate (Theorem 4.1) from Section 4
of `arXiv:2605.07842`:

1. **`L^p` Gaussian shift-invariant spaces (`MemShiftInvariantLp`)**: embeddings
   `V_β^p(φ) ⊆ V_β^q(φ) ⊆ L^q(ℝ)` for `1 ≤ p ≤ q ≤ ∞`.
2. **Anchor-point geometry and stability norms**: `SatisfiesConditionP` (Condition `(P)`),
   `maxAnchorGap`, `stabilityConst` (`C(σ, β)`), `mixedNorm` (`‖·‖_{α, ∞}`), `linftyNormOn`, and
   `phaseDistOn` (`min_{τ ∈ 𝕋} ‖f - τ g‖_{L^∞(I)}`), with attainment on the unit circle.
3. **Local STLCT stability (`norm_tensorProd_sub_le`, `abs_norm_sq_sub_le`,
   `local_stability_stlct`)**, together with the Gabor STFT specialization
   (`local_stability_gabor`).

## Main declarations

* `MemShiftInvariantLp`, `memShiftInvariantLp_mono`, `memLp_of_memShiftInvariantLp`
* `SatisfiesConditionP`, `maxAnchorGap`, `stabilityConst`, `mixedNorm`, `linftyNormOn`,
  `phaseDistOn`, `exists_norm_eq_one_linftyNormOn_eq_phaseDistOn`
* `norm_tensorProd_sub_le`, `abs_norm_sq_sub_le`, `local_stability_stlct`, `local_stability_gabor`

## Source correspondence

Corresponds to Subsection 2.2 and Section 4 of
`stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real InnerProductSpace ComplexConjugate MatrixGroups

namespace Papers.arxiv_2605_07842

/-! ### `L^p` Gaussian Shift-Invariant Spaces (`1 ≤ p ≤ ∞`) -/

/-- Membership in the `ℓ^p` Gaussian shift-invariant space `V_β^p(φ)` (`1 ≤ p ≤ ∞`). -/
def MemShiftInvariantLp (p : ℝ≥0∞) (σ β : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, Memℓp c p ∧
    (∀ t : ℝ, Summable (fun k : ℤ ↦ c k * (gaussianGen σ (t - β * k) : ℂ))) ∧
    f = shiftInvariantSeries (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) β c

theorem memShiftInvariantLp_def (p : ℝ≥0∞) (σ β : ℝ) (f : ℝ → ℂ) :
    MemShiftInvariantLp p σ β f =
      (∃ c : ℤ → ℂ, Memℓp c p ∧
        (∀ t : ℝ, Summable (fun k : ℤ ↦ c k * (gaussianGen σ (t - β * k) : ℂ))) ∧
        f = shiftInvariantSeries (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) β c) := by rfl

@[simp, grind =]
theorem memShiftInvariantLp_iff {p : ℝ≥0∞} {σ β : ℝ} {f : ℝ → ℂ} :
    MemShiftInvariantLp p σ β f ↔
      ∃ c : ℤ → ℂ, Memℓp c p ∧
        (∀ t : ℝ, Summable (fun k : ℤ ↦ c k * (gaussianGen σ (t - β * k) : ℂ))) ∧
        f = shiftInvariantSeries (fun t : ℝ ↦ (gaussianGen σ t : ℂ)) β c := by rfl

/-- At `p = ⊤`, `MemShiftInvariantLp ⊤ σ β f` coincides with `MemShiftInvariantInfty σ β f`. -/
theorem memShiftInvariantLp_top_iff {σ β : ℝ} {f : ℝ → ℂ} :
    MemShiftInvariantLp ⊤ σ β f ↔ MemShiftInvariantInfty σ β f := by
  rw [memShiftInvariantLp_iff, memShiftInvariantInfty_iff, memGenShiftInvariantInfty_iff]

/-- Monotonicity `V_β^p(φ) ⊆ V_β^q(φ)` for `p ≤ q`. -/
theorem memShiftInvariantLp_mono {p q : ℝ≥0∞} (hpq : p ≤ q) {σ β : ℝ} {f : ℝ → ℂ}
    (hf : MemShiftInvariantLp p σ β f) :
    MemShiftInvariantLp q σ β f := by
  obtain ⟨c, hc, hsum, rfl⟩ := hf
  exact ⟨c, hc.of_exponent_ge hpq, hsum, rfl⟩

/-- Embedding `V_β^p(φ) ⊆ L^p(ℝ)` for `1 ≤ p ≤ ∞`, `σ > 0`, and `β > 0`. -/
theorem memLp_of_memShiftInvariantLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ} (hf : MemShiftInvariantLp p σ β f) :
    MemLp f p volume := by
  by_cases htop : p = ⊤
  · subst htop
    exact memLp_top_of_memShiftInvariantInfty hσ hβ (memShiftInvariantLp_top_iff.mp hf)
  · have hf_top : MemShiftInvariantInfty σ β f :=
      memShiftInvariantLp_top_iff.mp (memShiftInvariantLp_mono le_top hf)
    have hcont := continuous_of_memShiftInvariantInfty hσ hβ hf_top
    obtain ⟨c, hc, _, hf_eq⟩ := hf
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    let r : ℝ := p.toReal
    have hr1 : 1 ≤ r := by
      have := ENNReal.toReal_mono htop hp1
      simpa using this
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hc_sum : Summable (fun k : ℤ ↦ ‖c k‖ ^ r) := (memℓp_gen_iff hr0).mp hc
    let a : ℝ := 1 / (2 * σ ^ 2)
    have ha : 0 < a := by positivity
    let S_max : ℝ := 1 + Real.sqrt (Real.pi / (β ^ 2 * a))
    have hS_max_pos : 0 < S_max := by dsimp only [S_max]; positivity
    have hφ_sum (t : ℝ) : Summable (fun k : ℤ ↦ gaussianGen σ (t - β * k)) ∧
        (∑' k : ℤ, gaussianGen σ (t - β * k)) ≤ S_max := by
      have hexp := summable_and_tsum_exp_neg_mul_add_sq_le (c := β ^ 2 * a) (by positivity)
        (-t / β)
      have hfn : (fun k : ℤ ↦ gaussianGen σ (t - β * k)) =
          fun k : ℤ ↦ Real.exp (-(β ^ 2 * a) * ((k : ℝ) + (-t / β)) ^ 2) := by
        funext k
        rw [gaussianGen_apply]
        congr 1; dsimp only [a]; field_simp [hσ.ne', hβ.ne']; ring
      rwa [hfn]
    have hφ_le1 (t : ℝ) (k : ℤ) : gaussianGen σ (t - β * k) ≤ 1 := by
      rw [gaussianGen_apply]
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hpt_rpow (t : ℝ) :
        ‖f t‖ ^ r ≤ S_max ^ (r - 1) * ∑' k : ℤ, ‖c k‖ ^ r * gaussianGen σ (t - β * k) := by
      have hc_top : Memℓp c ⊤ := hc.of_exponent_ge le_top
      obtain ⟨_, _, hsum_abs, _⟩ := summable_and_bound_shiftInvariantSeries_of_memWiener
        (memWienerShiftSpace_gaussianGen hσ) hβ hc_top
      have hsum_real : Summable (fun k : ℤ ↦ ‖c k‖ * gaussianGen σ (t - β * k)) := by
        refine (hsum_abs t).congr fun k ↦ ?_
        rw [norm_mul, Complex.norm_real, gaussianGen_apply,
          Real.norm_of_nonneg (Real.exp_nonneg _), ← gaussianGen_apply]
      have hcr_sum : Summable (fun k : ℤ ↦ ‖c k‖ ^ r * gaussianGen σ (t - β * k)) := by
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (by rw [gaussianGen_apply]; positivity))
          (fun k ↦ mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hφ_le1 t k))
          hc_sum
      have hnorm_le : ‖f t‖ ≤ ∑' k : ℤ, ‖c k‖ * gaussianGen σ (t - β * k) := by
        rw [hf_eq, shiftInvariantSeries_apply]
        refine (norm_tsum_le_tsum_norm (hsum_abs t)).trans_eq (tsum_congr fun k ↦ ?_)
        rw [norm_mul, Complex.norm_real, gaussianGen_apply,
          Real.norm_of_nonneg (Real.exp_nonneg _), ← gaussianGen_apply]
      have hfin_jensen (s : Finset ℤ) :
          (∑ k ∈ s, ‖c k‖ * gaussianGen σ (t - β * k)) ^ r ≤
            S_max ^ (r - 1) * ∑ k ∈ s, ‖c k‖ ^ r * gaussianGen σ (t - β * k) := by
        by_cases hs0 : s = ∅
        · subst hs0; simp [Real.zero_rpow hr0.ne']
        · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs0
          let W : ℝ := ∑ k ∈ s, gaussianGen σ (t - β * k)
          have hφ_pos (k : ℤ) : 0 < gaussianGen σ (t - β * k) := by
            rw [gaussianGen_apply]; exact Real.exp_pos _
          have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hφ_pos k) ⟨k₀, hk₀⟩
          have hW_le : W ≤ S_max :=
            ((hφ_sum t).1.sum_le_tsum s (fun k _ ↦ (hφ_pos k).le)).trans (hφ_sum t).2
          have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ r) :=
            convexOn_rpow hr1
          have hj := hconv.map_sum_le
            (t := s) (w := fun k ↦ gaussianGen σ (t - β * k) / W) (p := fun k ↦ ‖c k‖)
            (fun k _ ↦ div_nonneg (hφ_pos k).le hW_pos.le)
            (by rw [← Finset.sum_div, div_self hW_pos.ne'])
            (fun k _ ↦ norm_nonneg _)
          simp only [smul_eq_mul] at hj
          have hlhs : (∑ k ∈ s, gaussianGen σ (t - β * k) / W * ‖c k‖) =
              (∑ k ∈ s, ‖c k‖ * gaussianGen σ (t - β * k)) / W := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hrhs : (∑ k ∈ s, gaussianGen σ (t - β * k) / W * ‖c k‖ ^ r) =
              (∑ k ∈ s, ‖c k‖ ^ r * gaussianGen σ (t - β * k)) / W := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hlhs, hrhs, Real.div_rpow (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (norm_nonneg _) (hφ_pos k).le) hW_pos.le,
            div_le_iff₀ (Real.rpow_pos_of_pos hW_pos r)] at hj
          have hW_pow : W ^ r / W = W ^ (r - 1) := by
            rw [← Real.rpow_sub_one hW_pos.ne']
          have hmul_eq : (∑ k ∈ s, ‖c k‖ ^ r * gaussianGen σ (t - β * k)) / W * W ^ r =
              W ^ (r - 1) * ∑ k ∈ s, ‖c k‖ ^ r * gaussianGen σ (t - β * k) := by
            rw [div_mul_eq_mul_div, mul_div_assoc, hW_pow, mul_comm]
          rw [hmul_eq] at hj
          exact hj.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hW_pos.le hW_le (sub_nonneg.mpr hr1))
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (hφ_pos k).le))
      have htend_lhs : Tendsto (fun s : Finset ℤ ↦
          (∑ k ∈ s, ‖c k‖ * gaussianGen σ (t - β * k)) ^ r) atTop
          (𝓝 ((∑' k : ℤ, ‖c k‖ * gaussianGen σ (t - β * k)) ^ r)) :=
        (Real.continuousAt_rpow_const _ _ (Or.inr hr0.le)).tendsto.comp hsum_real.hasSum
      have htend_rhs : Tendsto (fun s : Finset ℤ ↦
          S_max ^ (r - 1) * ∑ k ∈ s, ‖c k‖ ^ r * gaussianGen σ (t - β * k)) atTop
          (𝓝 (S_max ^ (r - 1) * ∑' k : ℤ, ‖c k‖ ^ r * gaussianGen σ (t - β * k))) :=
        hcr_sum.hasSum.const_mul _
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hr0.le).trans
        (le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hfin_jensen))
    rw [memLp_iff, eLpNorm_eq_eLpNorm' hp0 htop hcont.aestronglyMeasurable, eLpNorm']
    change (∫⁻ t : ℝ, ‖f t‖ₑ ^ r ∂volume) ^ (1 / r) < ⊤
    have hlt_top : ∫⁻ t : ℝ, ‖f t‖ₑ ^ r ∂volume < ⊤ := by
      have hle_enn (t : ℝ) : ‖f t‖ₑ ^ r ≤
          ENNReal.ofReal (S_max ^ (r - 1)) *
            ∑' k : ℤ, ENNReal.ofReal (‖c k‖ ^ r) * ENNReal.ofReal (gaussianGen σ (t - β * k)) := by
        have hcr_sum : Summable (fun k : ℤ ↦ ‖c k‖ ^ r * gaussianGen σ (t - β * k)) :=
          Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (by rw [gaussianGen_apply]; positivity))
            (fun k ↦ mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hφ_le1 t k))
            hc_sum
        have henn_norm : ‖f t‖ₑ ^ r = ENNReal.ofReal (‖f t‖ ^ r) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
        rw [henn_norm]
        refine (ENNReal.ofReal_le_ofReal (hpt_rpow t)).trans_eq ?_
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hS_max_pos.le _),
          ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (by rw [gaussianGen_apply]; positivity)) hcr_sum]
        congr 1; refine tsum_congr fun k ↦ ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)
      have hmeas_k (k : ℤ) : AEMeasurable
          (fun t : ℝ ↦ ENNReal.ofReal (‖c k‖ ^ r) *
            ENNReal.ofReal (gaussianGen σ (t - β * k))) volume :=
        aemeasurable_const.mul
          (((continuous_gaussianGen σ).comp
            (continuous_id.sub continuous_const)).measurable.ennreal_ofReal.aemeasurable)
      have hint_φ : ∫⁻ t : ℝ, ENNReal.ofReal (gaussianGen σ t) ∂volume =
          ENNReal.ofReal (Real.sqrt (2 * Real.pi) * σ) := by
        have hg : Integrable (gaussianGen σ) volume := by
          have hb : (0 : ℝ) < 1 / (2 * σ ^ 2) := by positivity
          refine (integrable_exp_neg_mul_sq hb).congr (.of_forall fun t ↦ ?_)
          dsimp only; rw [gaussianGen_apply]; congr 1; ring
        rw [← ofReal_integral_eq_lintegral_ofReal hg
          (Eventually.of_forall fun t ↦ by rw [gaussianGen_apply]; positivity)]
        congr 1
        have h1 : (∫ t : ℝ, gaussianGen σ t) = ∫ t : ℝ, Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2) :=
          integral_congr_ae
            (.of_forall fun t ↦ by dsimp only; rw [gaussianGen_apply]; congr 1; ring)
        rw [h1, integral_gaussian (1 / (2 * σ ^ 2)),
          show Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 by field_simp [hσ.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
      calc (∫⁻ t : ℝ, ‖f t‖ₑ ^ r ∂volume)
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal (S_max ^ (r - 1)) *
              ∑' k : ℤ, ENNReal.ofReal (‖c k‖ ^ r) *
                ENNReal.ofReal (gaussianGen σ (t - β * k)) ∂volume :=
            lintegral_mono hle_enn
        _ = ENNReal.ofReal (S_max ^ (r - 1)) *
              ∑' k : ℤ, ENNReal.ofReal (‖c k‖ ^ r) *
                ∫⁻ t : ℝ, ENNReal.ofReal (gaussianGen σ (t - β * k)) ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hmeas_k]
            congr 1; exact tsum_congr fun k ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (S_max ^ (r - 1)) *
              (ENNReal.ofReal (∑' k : ℤ, ‖c k‖ ^ r) *
                ENNReal.ofReal (Real.sqrt (2 * Real.pi) * σ)) := by
            have htr (k : ℤ) : (∫⁻ t : ℝ, ENNReal.ofReal (gaussianGen σ (t - β * k)) ∂volume) =
                ENNReal.ofReal (Real.sqrt (2 * Real.pi) * σ) := by
              rw [lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (gaussianGen σ u)) (β * k),
                hint_φ]
            simp_rw [htr, ENNReal.tsum_mul_right,
              ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hc_sum]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr0.le) hlt_top.ne

/-! ### Condition `(P)`, Stability Constant `C(σ, β)`, Mixed Norm, and Phase Distance -/

/-- **Condition `(P)`**: `J ≥ 2` strictly increasing anchor points `p_0 < ⋯ < p_{J-1}` at which
`‖f (p j)‖ ≥ γ > 0` (`stlct_pr_arXiv.tex`, Section 4). -/
def SatisfiesConditionP (f : ℝ → ℂ) {J : ℕ} (p : Fin J → ℝ) (γ : ℝ) : Prop :=
  2 ≤ J ∧ StrictMono p ∧ 0 < γ ∧ ∀ j : Fin J, γ ≤ ‖f (p j)‖

theorem satisfiesConditionP_def (f : ℝ → ℂ) {J : ℕ} (p : Fin J → ℝ) (γ : ℝ) :
    SatisfiesConditionP f p γ =
      (2 ≤ J ∧ StrictMono p ∧ 0 < γ ∧ ∀ j : Fin J, γ ≤ ‖f (p j)‖) := by rfl

@[simp, grind =]
theorem satisfiesConditionP_iff {f : ℝ → ℂ} {J : ℕ} {p : Fin J → ℝ} {γ : ℝ} :
    SatisfiesConditionP f p γ ↔
      2 ≤ J ∧ StrictMono p ∧ 0 < γ ∧ ∀ j : Fin J, γ ≤ ‖f (p j)‖ := by rfl

/-- Maximal adjacent anchor spacing `r := max_{1 ≤ j ≤ J - 1} (p_{j+1} - p_j)`. -/
def maxAnchorGap {J : ℕ} (p : Fin J → ℝ) : ℝ :=
  if hJ : 2 ≤ J then
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun k : Fin (J - 1) ↦ p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩)
  else 0

theorem maxAnchorGap_of_two_le {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) :
    maxAnchorGap p =
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun k : Fin (J - 1) ↦ p ⟨k.1 + 1, by omega⟩ - p ⟨k.1, by omega⟩) := by
  simp [maxAnchorGap, hJ]

/-- Every adjacent anchor gap `p_{k+1} - p_k` is bounded by `maxAnchorGap p`. -/
theorem sub_le_maxAnchorGap {J : ℕ} (hJ : 2 ≤ J) (p : Fin J → ℝ) (k : ℕ) (hk : k + 1 < J) :
    p ⟨k + 1, hk⟩ - p ⟨k, by omega⟩ ≤ maxAnchorGap p := by
  rw [maxAnchorGap_of_two_le hJ]
  exact Finset.le_sup' (fun i : Fin (J - 1) ↦ p ⟨i.1 + 1, by omega⟩ - p ⟨i.1, by omega⟩)
    (Finset.mem_univ (⟨k, by omega⟩ : Fin (J - 1)))

/-- Strict positivity `0 < maxAnchorGap p` for strictly increasing anchors with `2 ≤ J`. -/
theorem maxAnchorGap_pos {J : ℕ} (hJ : 2 ≤ J) {p : Fin J → ℝ} (hp : StrictMono p) :
    0 < maxAnchorGap p := by
  have h01 : (⟨0, by omega⟩ : Fin J) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
  exact (sub_pos.mpr (hp h01)).trans_le (sub_le_maxAnchorGap hJ p 0 (by omega))

/-- Dual shift stability constant `C(σ, β) := sup_{t ∈ ℝ} ∑_{n ∈ ℤ} |T_{(β/2) n} 𝓕⁻¹ Λ(t)|`
(Eq. (4.2)). -/
def stabilityConst (σ β : ℝ) : ℝ :=
  ⨆ t : ℝ, ∑' n : ℤ, ‖(𝓕⁻ (lambdaFun σ β)) (t - (β / 2) * n)‖

theorem stabilityConst_def (σ β : ℝ) :
    stabilityConst σ β =
      ⨆ t : ℝ, ∑' n : ℤ, ‖(𝓕⁻ (lambdaFun σ β)) (t - (β / 2) * n)‖ := by rfl

/-- Pointwise bound on `∑' n : ℤ, ‖(𝓕⁻¹ Λ)(t - (β / 2) * n)‖` by `dualShiftConst σ β`. -/
theorem tsum_norm_fourierInv_lambdaFun_le_dualShiftConst {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (t : ℝ) :
    Summable (fun n : ℤ ↦ ‖(𝓕⁻ (lambdaFun σ β)) (t - (β / 2) * n)‖) ∧
      (∑' n : ℤ, ‖(𝓕⁻ (lambdaFun σ β)) (t - (β / 2) * n)‖) ≤ dualShiftConst σ β := by
  have h := summable_and_tsum_norm_translate_dualTensorGaussian_le hσ hβ 0 t
  have hfn : (fun n : ℤ ↦ ‖dualTensorGaussian σ β 0 (t - (β / 2) * n)‖) =
      fun n : ℤ ↦ Real.sqrt 2 * ‖(𝓕⁻ (lambdaFun σ β)) (t - (β / 2) * n)‖ := by
    funext n
    rw [dualTensorGaussian_apply, zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      Real.exp_zero, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [hfn, tsum_mul_left, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, mul_one] at h
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  exact ⟨(summable_mul_left_iff hrt2.ne').mp h.1, le_of_mul_le_mul_left h.2 hrt2⟩

/-- `BddAbove` property ensuring `stabilityConst σ β` is never a junk supremum. -/
theorem bddAbove_range_tsum_fourierInv_lambdaFun {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    BddAbove (Set.range fun t : ℝ ↦ ∑' n : ℤ, ‖(𝓕⁻ (lambdaFun σ β)) (t - (β / 2) * n)‖) :=
  ⟨dualShiftConst σ β, by
    rintro _ ⟨t, rfl⟩
    exact (tsum_norm_fourierInv_lambdaFun_le_dualShiftConst hσ hβ t).2⟩

/-- Pointwise bound `∑' n : ℤ, ‖(𝓕⁻¹ Λ)(t - (β / 2) * n)‖ ≤ stabilityConst σ β`. -/
theorem tsum_norm_fourierInv_lambdaFun_le_stabilityConst {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (t : ℝ) :
    (∑' n : ℤ, ‖(𝓕⁻ (lambdaFun σ β)) (t - (β / 2) * n)‖) ≤ stabilityConst σ β :=
  le_ciSup (bddAbove_range_tsum_fourierInv_lambdaFun hσ hβ) t

/-- Nonnegativity of `stabilityConst σ β`. -/
theorem stabilityConst_nonneg {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 ≤ stabilityConst σ β :=
  (tsum_nonneg fun _ ↦ norm_nonneg _).trans
    (tsum_norm_fourierInv_lambdaFun_le_stabilityConst hσ hβ 0)

/-- Strict positivity of `stabilityConst σ β` for `σ > 0` and `β > 0`. -/
theorem stabilityConst_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < stabilityConst σ β := by
  by_contra hle
  push Not at hle
  have hzero_fn : 𝓕⁻ (lambdaFun σ β) = 0 := by
    funext t
    have h0 : (∑' n : ℤ, ‖(𝓕⁻ (lambdaFun σ β)) (t - (β / 2) * n)‖) ≤ 0 :=
      (tsum_norm_fourierInv_lambdaFun_le_stabilityConst hσ hβ t).trans hle
    have hterm := (tsum_norm_fourierInv_lambdaFun_le_dualShiftConst hσ hβ t).1.le_tsum (0 : ℤ)
      (fun _ _ ↦ norm_nonneg _)
    simp only [Int.cast_zero, mul_zero, sub_zero] at hterm
    exact norm_le_zero_iff.mp (hterm.trans h0)
  have hlam0 : lambdaFun σ β 0 = 0 := by
    rw [← fourier_fourierInv_lambdaFun hσ hβ, hzero_fn]
    simp [Real.fourier_eq']
  rw [lambdaFun_apply] at hlam0
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), Real.exp_zero, Complex.ofReal_one,
    Complex.ofReal_zero] at hlam0
  have hc0 : 0 < Real.exp (-β ^ 2 / (8 * σ ^ 2)) := Real.exp_pos _
  have hc1 : Real.exp (-β ^ 2 / (8 * σ ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_div, neg_lt_zero]; positivity)
  have hne := div_ne_zero one_ne_zero (jacobiThetaThree_ne_zero_of_real 0 hc0 hc1)
  exact hne hlam0

/-- Upper bound `stabilityConst σ β ≤ dualShiftConst σ β` (Eq. (4.3)). -/
theorem stabilityConst_le_dualShiftConst {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    stabilityConst σ β ≤ dualShiftConst σ β :=
  ciSup_le fun t ↦ (tsum_norm_fourierInv_lambdaFun_le_dualShiftConst hσ hβ t).2

/-- Exact `stabilityConst` bound on shifted tensor-Gaussian dual sums:
`∑' n : ℤ, ‖φ̃_ξ(t - (β / 2) * n)‖ ≤ √2 exp(ξ² / (4 σ²)) stabilityConst σ β`. -/
theorem tsum_norm_dualTensorGaussian_le_stabilityConst {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (ξ t : ℝ) :
    (∑' n : ℤ, ‖dualTensorGaussian σ β ξ (t - (β / 2) * n)‖) ≤
      Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) * stabilityConst σ β := by
  have hfn : (fun n : ℤ ↦ ‖dualTensorGaussian σ β ξ (t - (β / 2) * n)‖) =
      fun n : ℤ ↦ Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) *
        ‖(𝓕⁻ (lambdaFun σ β)) ((t - ξ / 2) - (β / 2) * n)‖ := by
    funext n
    rw [dualTensorGaussian_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity),
      show t - (β / 2) * (n : ℝ) - ξ / 2 = (t - ξ / 2) - (β / 2) * (n : ℝ) by ring]
  rw [hfn, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left
    (tsum_norm_fourierInv_lambdaFun_le_stabilityConst hσ hβ (t - ξ / 2)) (by positivity)

/-- Mixed semi-discrete norm `‖F‖_{α, ∞} := sup_{n ∈ ℤ} ∫_{ℝ} ‖F(α n, s)‖ ds`. -/
def mixedNorm {E : Type*} [NormedAddCommGroup E] (α : ℝ) (F : ℝ → ℝ → E) : ℝ :=
  ⨆ n : ℤ, ∫ s : ℝ, ‖F (α * n) s‖

theorem mixedNorm_def {E : Type*} [NormedAddCommGroup E] (α : ℝ) (F : ℝ → ℝ → E) :
    mixedNorm α F = ⨆ n : ℤ, ∫ s : ℝ, ‖F (α * n) s‖ := by rfl

/-- Difference of squared STLCT magnitudes `|S_{φ̌}^A f(x, s)|² - |S_{φ̌}^A g(x, s)|²`. -/
def stlctSqDiff (A : SL(2, ℝ)) (σ : ℝ) (f g : ℝ → ℂ) (x s : ℝ) : ℝ :=
  ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) f x s‖ ^ 2 -
    ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) g x s‖ ^ 2

@[simp, grind =]
theorem stlctSqDiff_apply (A : SL(2, ℝ)) (σ : ℝ) (f g : ℝ → ℂ) (x s : ℝ) :
    stlctSqDiff A σ f g x s =
      ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) f x s‖ ^ 2 -
        ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) g x s‖ ^ 2 := by rfl

private lemma integral_norm_stlct_sq_le {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℂ} (hf_top : MemLp f ⊤ volume) (x : ℝ) :
    ∫ s : ℝ, ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) f x s‖ ^ 2 ≤
      (eLpNormEssSup f volume).toReal ^ 2 * (σ * Real.sqrt Real.pi) := by
  have htop : eLpNormEssSup f volume ≠ ⊤ := by
    have hlt := hf_top.eLpNorm_lt_top.ne
    rwa [eLpNorm_exponent_top hf_top.aestronglyMeasurable] at hlt
  have hlem4 := l2Inner_tensorProd_eq_fourier_stlct hb hf_top (integrable_gaussianGen hσ)
    (memLp_two_gaussianGen hσ) x 0
  have hfour0 :
      𝓕 (fun s : ℝ ↦ (‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) f x s‖ ^ 2 : ℂ))
        0 =
      ((∫ s : ℝ,
        ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) f x s‖ ^ 2 : ℝ) : ℂ) := by
    rw [Real.fourier_eq']
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      RCLike.inner_apply, conj_trivial, one_smul, ← Complex.ofReal_pow]
    exact integral_ofReal
  simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, one_mul] at hlem4
  rw [hfour0] at hlem4
  have hre := congrArg Complex.re hlem4.symm
  rw [Complex.ofReal_re] at hre
  rw [hre]
  calc (l2Inner (tensorProd f 0)
          (fun t : ℝ ↦ tensorProd (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) 0 (t - x))).re
      ≤ ‖l2Inner (tensorProd f 0)
          (fun t : ℝ ↦ tensorProd (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) 0 (t - x))‖ :=
        Complex.re_le_norm _
    _ ≤ ∫ t : ℝ, ‖tensorProd f 0 t *
          star (tensorProd (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) 0 (t - x))‖ := by
        rw [l2Inner_apply]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (eLpNormEssSup f volume).toReal ^ 2 *
          Real.exp (-(1 / σ ^ 2) * (t - x) ^ 2) := by
        have hg_int : Integrable (fun t : ℝ ↦
            (eLpNormEssSup f volume).toReal ^ 2 * Real.exp (-(1 / σ ^ 2) * (t - x) ^ 2)) volume :=
          ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / σ ^ 2)).comp_sub_right x).const_mul _
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hg_int ?_
        filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with t ht
        have hft : ‖f t‖ ≤ (eLpNormEssSup f volume).toReal := by
          simpa [toReal_eNorm] using ENNReal.toReal_mono htop ht
        rw [norm_mul, norm_star, tensorProd_apply, tensorProd_apply, sub_zero, sub_zero,
          norm_mul, norm_star, ← sq, norm_mul, norm_star, Complex.norm_real, gaussianGen_apply,
          Real.norm_of_nonneg (Real.exp_nonneg _), ← sq, ← Real.exp_nat_mul]
        have hexp_eq : (2 : ℕ) * (-(t - x) ^ 2 / (2 * σ ^ 2)) = -(1 / σ ^ 2) * (t - x) ^ 2 := by
          push_cast; field_simp [hσ.ne']
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hft 2)
          (Real.exp_nonneg _)
    _ = (eLpNormEssSup f volume).toReal ^ 2 * (σ * Real.sqrt Real.pi) := by
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun a : ℝ ↦ Real.exp (-(1 / σ ^ 2) * a ^ 2)) x]
        have hg := integral_gaussian (1 / σ ^ 2)
        have hsqrt : Real.sqrt (Real.pi / (1 / σ ^ 2)) = σ * Real.sqrt Real.pi := by
          rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hσ.le,
            mul_comm]
        simpa only [neg_mul, hsqrt] using congrArg ((eLpNormEssSup f volume).toReal ^ 2 * ·) hg

/-- `L¹(ℝ)` integrability of `s ↦ stlctSqDiff A σ f g x s` for `f, g ∈ V_β^∞(φ)`. -/
theorem integrable_stlctSqDiff {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g) (x : ℝ) :
    Integrable (stlctSqDiff A σ f g x) volume :=
  (integrable_norm_stlct_sq hb (memLp_top_of_memShiftInvariantInfty hσ hβ hf)
    (integrable_gaussianGen hσ) (memLp_two_gaussianGen hσ) x).sub
    (integrable_norm_stlct_sq hb (memLp_top_of_memShiftInvariantInfty hσ hβ hg)
      (integrable_gaussianGen hσ) (memLp_two_gaussianGen hσ) x)

/-- Uniform `BddAbove` property of `n ↦ ∫ s, ‖stlctSqDiff A σ f g (α * n) s‖` for
`f, g ∈ V_β^∞(φ)`, guaranteeing `mixedNorm` is never a junk supremum. -/
theorem bddAbove_stlctSqDiff_l1 {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (α : ℝ) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g) :
    BddAbove (Set.range fun n : ℤ ↦ ∫ s : ℝ, ‖stlctSqDiff A σ f g (α * n) s‖) := by
  have hf_top := memLp_top_of_memShiftInvariantInfty hσ hβ hf
  have hg_top := memLp_top_of_memShiftInvariantInfty hσ hβ hg
  refine ⟨((eLpNormEssSup f volume).toReal ^ 2 + (eLpNormEssSup g volume).toReal ^ 2) *
    (σ * Real.sqrt Real.pi), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hint_f := integrable_norm_stlct_sq hb hf_top (integrable_gaussianGen hσ)
    (memLp_two_gaussianGen hσ) (α * n)
  have hint_g := integrable_norm_stlct_sq hb hg_top (integrable_gaussianGen hσ)
    (memLp_two_gaussianGen hσ) (α * n)
  calc (∫ s : ℝ, ‖stlctSqDiff A σ f g (α * n) s‖)
      ≤ ∫ s : ℝ, (‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) f (α * n) s‖ ^ 2 +
          ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) g (α * n) s‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_f.add hint_g) (Eventually.of_forall fun s ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [stlctSqDiff_apply, Real.norm_eq_abs]
        exact (abs_sub _ _).trans_eq
          (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
    _ = (∫ s : ℝ, ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) f (α * n) s‖ ^ 2) +
          ∫ s : ℝ, ‖stlct A (chirpMod A (fun u : ℝ ↦ (gaussianGen σ u : ℂ))) g (α * n) s‖ ^ 2 :=
        integral_add hint_f hint_g
    _ ≤ (eLpNormEssSup f volume).toReal ^ 2 * (σ * Real.sqrt Real.pi) +
          (eLpNormEssSup g volume).toReal ^ 2 * (σ * Real.sqrt Real.pi) :=
        add_le_add (integral_norm_stlct_sq_le hb hσ hf_top (α * n))
          (integral_norm_stlct_sq_le hb hσ hg_top (α * n))
    _ = _ := by ring

/-- Slice bound `∫ s, ‖stlctSqDiff A σ f g (α * n) s‖ ≤ mixedNorm α (stlctSqDiff A σ f g)`. -/
theorem integral_stlctSqDiff_le_mixedNorm {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (α : ℝ) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g) (n : ℤ) :
    (∫ s : ℝ, ‖stlctSqDiff A σ f g (α * n) s‖) ≤ mixedNorm α (stlctSqDiff A σ f g) :=
  le_ciSup (bddAbove_stlctSqDiff_l1 hb hσ hβ α hf hg) n

/-- Nonnegativity of `mixedNorm α (stlctSqDiff A σ f g)` for `f, g ∈ V_β^∞(φ)`. -/
theorem mixedNorm_stlctSqDiff_nonneg {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (α : ℝ) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g) :
    0 ≤ mixedNorm α (stlctSqDiff A σ f g) :=
  (integral_nonneg fun _ ↦ norm_nonneg _).trans
    (integral_stlctSqDiff_le_mixedNorm hb hσ hβ α hf hg 0)

/-- Essential supremum norm `‖f‖_{L^∞(I)}` on a subset `I ⊆ ℝ`. -/
def linftyNormOn (I : Set ℝ) (f : ℝ → ℂ) : ℝ :=
  (eLpNormEssSup f (volume.restrict I)).toReal

theorem linftyNormOn_def (I : Set ℝ) (f : ℝ → ℂ) :
    linftyNormOn I f = (eLpNormEssSup f (volume.restrict I)).toReal := by rfl

/-- Agreement of `linftyNormOn I f` with `(eLpNorm f ⊤ (volume.restrict I)).toReal` for strongly
measurable functions. -/
theorem linftyNormOn_eq_eLpNorm {I : Set ℝ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict I)) :
    linftyNormOn I f = (eLpNorm f ⊤ (volume.restrict I)).toReal := by
  rw [linftyNormOn_def, eLpNorm_exponent_top hf]

/-- Nonnegativity of `linftyNormOn I f`. -/
theorem linftyNormOn_nonneg (I : Set ℝ) (f : ℝ → ℂ) :
    0 ≤ linftyNormOn I f := ENNReal.toReal_nonneg

/-- Pointwise upper bound implies `linftyNormOn I f ≤ C` for `C ≥ 0` on measurable `I`. -/
theorem linftyNormOn_le_of_forall_le {I : Set ℝ} (hI : MeasurableSet I) {f : ℝ → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ t ∈ I, ‖f t‖ ≤ C) :
    linftyNormOn I f ≤ C := by
  have hae : ∀ᵐ t ∂volume.restrict I, ‖f t‖ ≤ C :=
    (ae_restrict_mem hI).mono hf
  have henn := eLpNormEssSup_le_of_ae_bound hae
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq (ENNReal.toReal_ofReal hC)

/-- Finiteness `eLpNormEssSup f (volume.restrict I) < ⊤` when `f` is bounded on measurable `I`. -/
theorem eLpNormEssSup_restrict_lt_top_of_bdd {I : Set ℝ} (hI : MeasurableSet I) {f : ℝ → ℂ}
    {C : ℝ} (hf : ∀ t ∈ I, ‖f t‖ ≤ C) :
    eLpNormEssSup f (volume.restrict I) < ⊤ :=
  (eLpNormEssSup_le_of_ae_bound ((ae_restrict_mem hI).mono hf)).trans_lt ENNReal.ofReal_lt_top

/-- Triangle inequality `linftyNormOn I (f + g) ≤ linftyNormOn I f + linftyNormOn I g` for
bounded functions on `I`. -/
theorem linftyNormOn_add_le {I : Set ℝ} {f g : ℝ → ℂ}
    (hf : eLpNormEssSup f (volume.restrict I) < ⊤)
    (hg : eLpNormEssSup g (volume.restrict I) < ⊤) :
    linftyNormOn I (fun t ↦ f t + g t) ≤ linftyNormOn I f + linftyNormOn I g := by
  rw [linftyNormOn_def, linftyNormOn_def, linftyNormOn_def,
    ← ENNReal.toReal_add hf.ne hg.ne]
  exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hf, hg⟩).ne
    (eLpNormEssSup_add_le (f := f) (g := g) (μ := volume.restrict I))

/-- Pointwise evaluation bound `‖f x‖ ≤ linftyNormOn (Set.Icc a b) f` for continuous `f` on any
non-degenerate closed interval `[a, b]` (`a < b`). -/
theorem norm_le_linftyNormOn_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : Continuous f)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖f x‖ ≤ linftyNormOn (Set.Icc a b) f := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (hf.norm)).bddAbove
  have hfin : eLpNormEssSup f (volume.restrict (Set.Icc a b)) < ⊤ :=
    eLpNormEssSup_restrict_lt_top_of_bdd measurableSet_Icc fun t ht ↦ hM ⟨t, ht, rfl⟩
  by_contra hlt
  push Not at hlt
  let L : ℝ := linftyNormOn (Set.Icc a b) f
  let ε : ℝ := (‖f x‖ - L) / 2
  have hε : 0 < ε := by dsimp only [ε, L]; linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hf.norm x ε hε
  let lo : ℝ := max a (x - δ / 2)
  let hi : ℝ := min b (x + δ / 2)
  have hlo_lt_hi : lo < hi := by
    dsimp only [lo, hi]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  let J : Set ℝ := Set.Icc lo hi
  have hJI : J ⊆ Set.Icc a b := fun y hy ↦
    ⟨(le_max_left a _).trans hy.1, hy.2.trans (min_le_left b _)⟩
  have hJ_gt : ∀ y ∈ J, ENNReal.ofReal L < ‖f y‖ₑ := fun y hy ↦ by
    have hyd : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (x - δ / 2)).trans hy.1],
        by linarith [hy.2.trans (min_le_right b (x + δ / 2))]⟩
    have hny : ‖f x‖ - ε < ‖f y‖ := by
      have h1 := hδ y hyd
      rw [Real.dist_eq, abs_lt] at h1
      linarith [h1.1]
    have hLy : L < ‖f y‖ := by dsimp only [ε] at hny; linarith
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (linftyNormOn_nonneg _ _)).mpr hLy
  have hae := ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Set.Icc a b))
  have hL_eq : ENNReal.ofReal L = eLpNormEssSup f (volume.restrict (Set.Icc a b)) :=
    ENNReal.ofReal_toReal hfin.ne
  rw [← hL_eq, eventually_iff_exists_mem] at hae
  obtain ⟨S, hS_mem, hS_le⟩ := hae
  have hJS_empty : J ∩ S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyJ, hyS⟩ ↦
    (not_le_of_gt (hJ_gt y hyJ)) (hS_le y hyS)
  have hJc : J ⊆ Sᶜ := fun y hyJ hyS ↦ by
    have : y ∈ (∅ : Set ℝ) := hJS_empty ▸ ⟨hyJ, hyS⟩
    exact this
  have hvol_zero : (volume.restrict (Set.Icc a b)) Sᶜ = 0 := mem_ae_iff.mp hS_mem
  have hvol_J_zero : (volume.restrict (Set.Icc a b)) J = 0 :=
    measure_mono_null hJc hvol_zero
  rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hJI, Real.volume_Icc]
    at hvol_J_zero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlo_lt_hi)).ne' hvol_J_zero

/-- Subset monotonicity `linftyNormOn I₁ f ≤ linftyNormOn I₂ f` when `I₁ ⊆ I₂` and `f` is
essentially bounded on `I₂`. -/
theorem linftyNormOn_mono {I₁ I₂ : Set ℝ} (hsub : I₁ ⊆ I₂) {f : ℝ → ℂ}
    (hfin : eLpNormEssSup f (volume.restrict I₂) < ⊤) :
    linftyNormOn I₁ f ≤ linftyNormOn I₂ f :=
  ENNReal.toReal_mono hfin.ne
    (eLpNormEssSup_mono_measure f (Measure.restrict_mono hsub le_rfl).absolutelyContinuous)

/-- Phase-aligned `L^∞(I)` distance `min_{τ ∈ 𝕋} ‖f - τ g‖_{L^∞(I)}`. -/
def phaseDistOn (I : Set ℝ) (f g : ℝ → ℂ) : ℝ :=
  sInf ((fun τ : ℂ ↦ linftyNormOn I (fun t ↦ f t - τ * g t)) '' Metric.sphere (0 : ℂ) 1)

theorem phaseDistOn_def (I : Set ℝ) (f g : ℝ → ℂ) :
    phaseDistOn I f g =
      sInf ((fun τ : ℂ ↦ linftyNormOn I (fun t ↦ f t - τ * g t)) '' Metric.sphere (0 : ℂ) 1) := by
  rfl

/-- Nonnegativity of `phaseDistOn I f g`. -/
theorem phaseDistOn_nonneg (I : Set ℝ) (f g : ℝ → ℂ) :
    0 ≤ phaseDistOn I f g := by
  rw [phaseDistOn_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, rfl⟩
  exact linftyNormOn_nonneg _ _

/-- Upper bound `phaseDistOn I f g ≤ linftyNormOn I (fun t ↦ f t - τ * g t)` for any unimodular
`τ ∈ ℂ` with `‖τ‖ = 1`. -/
theorem phaseDistOn_le_of_norm_eq_one (I : Set ℝ) (f g : ℝ → ℂ) {τ : ℂ} (hτ : ‖τ‖ = 1) :
    phaseDistOn I f g ≤ linftyNormOn I (fun t ↦ f t - τ * g t) := by
  rw [phaseDistOn_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact linftyNormOn_nonneg _ _⟩
    ⟨τ, by simpa [Metric.mem_sphere] using hτ, rfl⟩

/-- Attainment of the minimum in `phaseDistOn I f g` on the unit circle `‖τ‖ = 1` whenever `f`
and `g` are essentially bounded on `I`. -/
theorem exists_norm_eq_one_linftyNormOn_eq_phaseDistOn {I : Set ℝ} {f g : ℝ → ℂ}
    (hf : eLpNormEssSup f (volume.restrict I) < ⊤)
    (hg : eLpNormEssSup g (volume.restrict I) < ⊤) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ linftyNormOn I (fun t ↦ f t - τ * g t) = phaseDistOn I f g := by
  let Φ : ℂ → ℝ := fun z ↦ linftyNormOn I (fun t ↦ f t - z * g t)
  have hfin_diff (z : ℂ) : eLpNormEssSup (fun t ↦ f t - z * g t) (volume.restrict I) < ⊤ := by
    have hzg : eLpNormEssSup (fun t ↦ -z * g t) (volume.restrict I) < ⊤ := by
      have hle : eLpNormEssSup (fun t ↦ -z * g t) (volume.restrict I) ≤
          ‖z‖₊ • eLpNormEssSup g (volume.restrict I) :=
        eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul
          (Eventually.of_forall fun t ↦ by simp)
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)
    have heq : (fun t ↦ f t - z * g t) = f + fun t ↦ -z * g t := by
      ext t; simp [sub_eq_add_neg]
    rw [heq]
    exact (eLpNormEssSup_add_le (f := f) (g := fun t ↦ -z * g t)
      (μ := volume.restrict I)).trans_lt (ENNReal.add_lt_top.mpr ⟨hf, hzg⟩)
  have hlip : ∀ z₁ z₂ : ℂ, |Φ z₁ - Φ z₂| ≤ ‖z₁ - z₂‖ * linftyNormOn I g := by
    intro z₁ z₂
    have hscale (c : ℂ) : linftyNormOn I (fun t ↦ c * g t) ≤ ‖c‖ * linftyNormOn I g := by
      have hle : eLpNormEssSup (fun t ↦ c * g t) (volume.restrict I) ≤
          ‖c‖₊ • eLpNormEssSup g (volume.restrict I) :=
        eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul
          (Eventually.of_forall fun t ↦ by simp)
      have htr := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.coe_lt_top hg).ne hle
      simpa [linftyNormOn_def, ENNReal.smul_def, smul_eq_mul] using htr
    have h1 : Φ z₁ ≤ Φ z₂ + ‖z₁ - z₂‖ * linftyNormOn I g := by
      have heq : (fun t ↦ f t - z₁ * g t) =
          fun t ↦ (f t - z₂ * g t) + (-(z₁ - z₂)) * g t := by ext t; ring
      dsimp only [Φ]
      rw [heq]
      have hsc_fin : eLpNormEssSup (fun t ↦ -(z₁ - z₂) * g t) (volume.restrict I) < ⊤ :=
        (eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul
          (c := ‖-(z₁ - z₂)‖₊) (Eventually.of_forall fun t ↦ by simp)).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)
      have hab := linftyNormOn_add_le (hfin_diff z₂) hsc_fin
      have hsc := (hscale (-(z₁ - z₂))).trans_eq (by rw [norm_neg])
      linarith
    have h2 : Φ z₂ ≤ Φ z₁ + ‖z₁ - z₂‖ * linftyNormOn I g := by
      have heq : (fun t ↦ f t - z₂ * g t) =
          fun t ↦ (f t - z₁ * g t) + (z₁ - z₂) * g t := by ext t; ring
      dsimp only [Φ]
      rw [heq]
      have hsc_fin : eLpNormEssSup (fun t ↦ (z₁ - z₂) * g t) (volume.restrict I) < ⊤ :=
        (eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul
          (c := ‖z₁ - z₂‖₊) (Eventually.of_forall fun t ↦ by simp)).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top hg)
      have hab := linftyNormOn_add_le (hfin_diff z₁) hsc_fin
      have hsc := hscale (z₁ - z₂)
      linarith
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hcont : Continuous Φ := by
    rw [Metric.continuous_iff]
    intro z ε hε
    refine ⟨ε / (linftyNormOn I g + 1), div_pos hε (by linarith [linftyNormOn_nonneg I g]),
      fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hw
    calc |Φ w - Φ z| ≤ ‖w - z‖ * linftyNormOn I g := hlip w z
      _ ≤ ‖w - z‖ * (linftyNormOn I g + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (linftyNormOn I g + 1)) * (linftyNormOn I g + 1) :=
          mul_lt_mul_of_pos_right hw (by linarith [linftyNormOn_nonneg I g])
      _ = ε := div_mul_cancel₀ ε (by linarith [linftyNormOn_nonneg I g])
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨τ, hτ_mem, hτ_min⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hne hcont.continuousOn
  have hτ_norm : ‖τ‖ = 1 := by simpa [Metric.mem_sphere] using hτ_mem
  refine ⟨τ, hτ_norm, le_antisymm ?_ (phaseDistOn_le_of_norm_eq_one I f g hτ_norm)⟩
  rw [phaseDistOn_def]
  refine le_csInf ⟨Φ τ, ⟨τ, hτ_mem, rfl⟩⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hτ_min hw

/-! ### Local Stability Estimate (Theorem 4.1) -/

/-- Pointwise tensor-product perturbation bound (Eq. (4.5)):
`‖f_ξ(t) - g_ξ(t)‖ ≤ √2 exp(ξ² / (4 σ²)) C(σ, β) ‖|S_{φ̌}^A f|² - |S_{φ̌}^A g|²‖_{β/2, ∞}`. -/
theorem norm_tensorProd_sub_le {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g) (ξ t : ℝ) :
    ‖tensorProd f ξ t - tensorProd g ξ t‖ ≤
      Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) * stabilityConst σ β *
        mixedNorm (β / 2) (stlctSqDiff A σ f g) := by
  have hf_top := memLp_top_of_memShiftInvariantInfty hσ hβ hf
  have hg_top := memLp_top_of_memShiftInvariantInfty hσ hβ hg
  let coeff (h : ℝ → ℂ) (n : ℤ) : ℂ :=
    Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) / (A 0 1 : ℂ)) *
      ∫ u : ℝ,
        (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) h ((β / 2) * n) u‖ ^ 2 : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ))
  let dual (n : ℤ) : ℂ := dualTensorGaussian σ β ξ (t - (β / 2) * n)
  have hsum_dual := (summable_and_tsum_norm_translate_dualTensorGaussian_le hσ hβ ξ t).1
  have hsum_h {h : ℝ → ℂ} (hh_top : MemLp h ⊤ volume) :
      Summable (fun n : ℤ ↦ coeff h n * dual n) := by
    let Ch : ℝ := (eLpNormEssSup h volume).toReal ^ 2 * (σ * Real.sqrt Real.pi)
    refine Summable.of_norm_bounded (hsum_dual.mul_left Ch) fun n ↦ ?_
    rw [norm_mul]
    have hexp1 :
        ‖Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ))‖ = 1 := by
      have harg : (Real.pi : ℂ) * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ) =
          ((Real.pi * (A 0 0 * β * n * ξ / A 0 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hc_le : ‖coeff h n‖ ≤ Ch := by
      dsimp only [coeff]
      rw [norm_mul, hexp1, one_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : (fun u : ℝ ↦
          ‖(‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) h
            ((β / 2) * n) u‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ))‖) =
          fun u : ℝ ↦
            ‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) h ((β / 2) * n) u‖ ^ 2 := by
        funext u
        have harg : -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ) =
            ((-2 * Real.pi * ξ * u / A 0 1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_pow,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [heq]
      exact integral_norm_stlct_sq_le hb hσ hh_top ((β / 2) * n)
    exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
  have hdiff_tsum :
      tensorProd f ξ t - tensorProd g ξ t =
        ∑' n : ℤ, (coeff f n - coeff g n) * dual n := by
    rw [tensorProd_eq_tsum_stlct hb hσ hβ hf ξ t, tensorProd_eq_tsum_stlct hb hσ hβ hg ξ t]
    change (∑' n : ℤ, coeff f n * dual n) - (∑' n : ℤ, coeff g n * dual n) = _
    rw [← (hsum_h hf_top).tsum_sub (hsum_h hg_top)]
    exact tsum_congr fun n ↦ (sub_mul _ _ _).symm
  have hint_mod {h : ℝ → ℂ} (hh_top : MemLp h ⊤ volume) (n : ℤ) :
      Integrable (fun u : ℝ ↦
        (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) h ((β / 2) * n) u‖ ^ 2 : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ))) volume := by
    have hbase := integrable_norm_stlct_sq hb hh_top (integrable_gaussianGen hσ)
      (memLp_two_gaussianGen hσ) ((β / 2) * n)
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦
        (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) h ((β / 2) * n) u‖ ^ 2 : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ))) volume := by
      refine ((hbase.ofReal.aestronglyMeasurable).mul
        (by fun_prop : Continuous fun u : ℝ ↦ Complex.exp
          (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) /
            (A 0 1 : ℂ))).aestronglyMeasurable).congr ?_
      exact Eventually.of_forall fun u ↦ by simp
    refine hbase.norm.mono' hmeas (Eventually.of_forall fun u ↦ ?_)
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ) =
        ((-2 * Real.pi * ξ * u / A 0 1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_pow,
      Complex.norm_real]
  have hcoeff_diff (n : ℤ) :
      ‖coeff f n - coeff g n‖ ≤ mixedNorm (β / 2) (stlctSqDiff A σ f g) := by
    dsimp only [coeff]
    rw [← mul_sub, norm_mul]
    have hexp1 :
        ‖Complex.exp (Real.pi * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ))‖ = 1 := by
      have harg : (Real.pi : ℂ) * Complex.I * (A 0 0 : ℂ) * (β : ℂ) * (n : ℂ) * (ξ : ℂ) /
          (A 0 1 : ℂ) =
          ((Real.pi * (A 0 0 * β * n * ξ / A 0 1) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul, ← integral_sub (hint_mod hf_top n) (hint_mod hg_top n)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hnorm_eq : (fun u : ℝ ↦
        ‖(‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) f ((β / 2) * n) u‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ)) -
          (‖stlct A (chirpMod A (fun s : ℝ ↦ (gaussianGen σ s : ℂ))) g ((β / 2) * n) u‖ ^ 2 : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ))‖) =
        fun u : ℝ ↦ ‖stlctSqDiff A σ f g ((β / 2) * n) u‖ := by
      funext u
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (u : ℂ) / (A 0 1 : ℂ) =
          ((-2 * Real.pi * ξ * u / A 0 1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [← sub_mul, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
        stlctSqDiff_apply]
    rw [hnorm_eq]
    exact integral_stlctSqDiff_le_mixedNorm hb hσ hβ (β / 2) hf hg n
  have hs_diff : Summable (fun n : ℤ ↦ ‖(coeff f n - coeff g n) * dual n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hcoeff_diff n) (norm_nonneg _))
      (hsum_dual.mul_left _)
  rw [hdiff_tsum]
  calc ‖∑' n : ℤ, (coeff f n - coeff g n) * dual n‖
      ≤ ∑' n : ℤ, ‖(coeff f n - coeff g n) * dual n‖ := norm_tsum_le_tsum_norm hs_diff
    _ ≤ ∑' n : ℤ, mixedNorm (β / 2) (stlctSqDiff A σ f g) * ‖dual n‖ :=
        hs_diff.tsum_le_tsum
          (fun n ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hcoeff_diff n) (norm_nonneg _))
          (hsum_dual.mul_left _)
    _ = mixedNorm (β / 2) (stlctSqDiff A σ f g) * ∑' n : ℤ, ‖dual n‖ := tsum_mul_left
    _ ≤ mixedNorm (β / 2) (stlctSqDiff A σ f g) *
          (Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) * stabilityConst σ β) :=
        mul_le_mul_of_nonneg_left (tsum_norm_dualTensorGaussian_le_stabilityConst hσ hβ ξ t)
          (mixedNorm_stlctSqDiff_nonneg hb hσ hβ (β / 2) hf hg)
    _ = _ := by ring

/-- Pointwise squared-modulus stability bound (Eq. (4.6)):
`|‖f t‖² - ‖g t‖²| ≤ √2 C(σ, β) ‖|S_{φ̌}^A f|² - |S_{φ̌}^A g|²‖_{β/2, ∞}`. -/
theorem abs_norm_sq_sub_le {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g) (t : ℝ) :
    |‖f t‖ ^ 2 - ‖g t‖ ^ 2| ≤
      Real.sqrt 2 * stabilityConst σ β * mixedNorm (β / 2) (stlctSqDiff A σ f g) := by
  have h0 := norm_tensorProd_sub_le hb hσ hβ hf hg 0 t
  have hlhs : ‖tensorProd f 0 t - tensorProd g 0 t‖ = |‖f t‖ ^ 2 - ‖g t‖ ^ 2| := by
    have hsq (h : ℝ → ℂ) : tensorProd h 0 t = ((‖h t‖ ^ 2 : ℝ) : ℂ) := by
      rw [tensorProd_apply, sub_zero, Complex.star_def, mul_comm, Complex.conj_mul',
        Complex.ofReal_pow]
    rw [hsq f, hsq g, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, mul_one] at h0
  exact h0

/-- **Local Stability of STLCT Phase Retrieval (Theorem 4.1)**:
for `f, g ∈ V_β^∞(φ)`, `p ∈ ℝ` with `f p ≠ 0` and `g p ≠ 0`, and `r > 0` with
`I = [p - r, p + r]`,
`min_{τ ∈ 𝕋} ‖f - τ g‖_{L^∞(I)} ≤ √2 ζ C(σ, β) ‖|S_{φ̌}^A f|² - |S_{φ̌}^A g|²‖_{β/2, ∞}`
where `ζ = (‖g p‖)⁻¹ (‖f‖_{L^∞(I)} / (‖f p‖ + ‖g p‖) + exp(r² / (4 σ²)))`. -/
theorem local_stability_stlct {A : SL(2, ℝ)} (hb : 0 < A 0 1) {σ β : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g)
    {p r : ℝ} (hfp : f p ≠ 0) (hgp : g p ≠ 0) (hr : 0 < r) :
    let I := Set.Icc (p - r) (p + r)
    let ζ := ‖g p‖⁻¹ * (linftyNormOn I f / (‖f p‖ + ‖g p‖) + Real.exp (r ^ 2 / (4 * σ ^ 2)))
    phaseDistOn I f g ≤
      Real.sqrt 2 * ζ * stabilityConst σ β * mixedNorm (β / 2) (stlctSqDiff A σ f g) := by
  intro I ζ
  have hfp_pos : 0 < ‖f p‖ := norm_pos_iff.mpr hfp
  have hgp_pos : 0 < ‖g p‖ := norm_pos_iff.mpr hgp
  have hf_cont := continuous_of_memShiftInvariantInfty hσ hβ hf
  let τ₁ : ℂ := star (g p) * (‖f p‖ : ℂ) / ((‖g p‖ : ℂ) * star (f p))
  have hτ₁_norm : ‖τ₁‖ = 1 := by
    dsimp only [τ₁]
    rw [norm_div, norm_mul, norm_mul, norm_star, norm_star, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hfp_pos.le, Real.norm_of_nonneg hgp_pos.le, mul_comm ‖g p‖ ‖f p‖,
      div_self (mul_pos hfp_pos hgp_pos).ne']
  let B : ℝ := Real.sqrt 2 * stabilityConst σ β * mixedNorm (β / 2) (stlctSqDiff A σ f g)
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (stabilityConst_nonneg hσ hβ))
      (mixedNorm_stlctSqDiff_nonneg hb hσ hβ (β / 2) hf hg)
  have hζ_nonneg : 0 ≤ ζ := by
    dsimp only [ζ]
    have := linftyNormOn_nonneg I f
    positivity
  refine (phaseDistOn_le_of_norm_eq_one I f g hτ₁_norm).trans ?_
  rw [show Real.sqrt 2 * ζ * stabilityConst σ β * mixedNorm (β / 2) (stlctSqDiff A σ f g) =
      ζ * B by dsimp only [B]; ring]
  refine linftyNormOn_le_of_forall_le measurableSet_Icc (mul_nonneg hζ_nonneg hB_nonneg)
    fun t ht ↦ ?_
  let ξ : ℝ := t - p
  have ht_eq : t = p + ξ := by dsimp only [ξ]; ring
  have hξ_abs : |ξ| ≤ r := abs_le.mpr ⟨by dsimp only [ξ]; linarith [ht.1],
    by dsimp only [ξ]; linarith [ht.2]⟩
  have hphase_eq :
      ‖f (p + ξ) - τ₁ * g (p + ξ)‖ =
        ‖((‖f p‖ : ℂ)⁻¹) * tensorProd f (-ξ) p - ((‖g p‖ : ℂ)⁻¹) * tensorProd g (-ξ) p‖ := by
    have hu : ‖star (f p) / (‖f p‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hfp_pos.le,
        div_self hfp_pos.ne']
    rw [← one_mul ‖f (p + ξ) - τ₁ * g (p + ξ)‖, ← hu, ← norm_mul]
    congr 1
    dsimp only [τ₁]
    rw [tensorProd_apply, tensorProd_apply, sub_neg_eq_add]
    have hfp_st : star (f p) ≠ 0 := star_ne_zero.mpr hfp
    have hfpC : (‖f p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfp_pos.ne'
    have hgpC : (‖g p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgp_pos.ne'
    field_simp [hfp_st, hfpC, hgpC]
  have htri :
      ‖((‖f p‖ : ℂ)⁻¹) * tensorProd f (-ξ) p - ((‖g p‖ : ℂ)⁻¹) * tensorProd g (-ξ) p‖ ≤
        |‖f p‖⁻¹ - ‖g p‖⁻¹| * ‖tensorProd f (-ξ) p‖ +
          ‖g p‖⁻¹ * ‖tensorProd f (-ξ) p - tensorProd g (-ξ) p‖ := by
    have hsplit :
        ((‖f p‖ : ℂ)⁻¹) * tensorProd f (-ξ) p - ((‖g p‖ : ℂ)⁻¹) * tensorProd g (-ξ) p =
          (((‖f p‖⁻¹ - ‖g p‖⁻¹ : ℝ) : ℂ) * tensorProd f (-ξ) p) +
            (((‖g p‖⁻¹ : ℝ) : ℂ) * (tensorProd f (-ξ) p - tensorProd g (-ξ) p)) := by
      push_cast; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (inv_nonneg.mpr hgp_pos.le)]
  have hfirst :
      |‖f p‖⁻¹ - ‖g p‖⁻¹| * ‖tensorProd f (-ξ) p‖ ≤
        ‖g p‖⁻¹ * (linftyNormOn I f / (‖f p‖ + ‖g p‖)) * B := by
    have hinv_diff :
        |‖f p‖⁻¹ - ‖g p‖⁻¹| * ‖f p‖ = |‖f p‖ ^ 2 - ‖g p‖ ^ 2| / (‖g p‖ * (‖f p‖ + ‖g p‖)) := by
      have h1 : ‖f p‖⁻¹ - ‖g p‖⁻¹ = (‖g p‖ - ‖f p‖) / (‖f p‖ * ‖g p‖) :=
        inv_sub_inv hfp_pos.ne' hgp_pos.ne'
      have h2 : |‖g p‖ - ‖f p‖| * (‖f p‖ + ‖g p‖) = |‖f p‖ ^ 2 - ‖g p‖ ^ 2| := by
        rw [abs_sub_comm ‖g p‖ ‖f p‖,
          ← abs_of_pos (add_pos hfp_pos hgp_pos), ← abs_mul,
          show (‖f p‖ - ‖g p‖) * (‖f p‖ + ‖g p‖) = ‖f p‖ ^ 2 - ‖g p‖ ^ 2 by ring]
      rw [h1, abs_div, abs_of_pos (mul_pos hfp_pos hgp_pos), ← h2]
      field_simp [hfp_pos.ne', hgp_pos.ne', (add_pos hfp_pos hgp_pos).ne']
    have htp_norm : ‖tensorProd f (-ξ) p‖ = ‖f p‖ * ‖f (p + ξ)‖ := by
      rw [tensorProd_apply, sub_neg_eq_add, norm_mul, norm_star, mul_comm]
    have hfx_le : ‖f (p + ξ)‖ ≤ linftyNormOn I f := by
      change ‖f (p + ξ)‖ ≤ linftyNormOn (Set.Icc (p - r) (p + r)) f
      exact norm_le_linftyNormOn_Icc (by linarith : p - r < p + r) hf_cont (ht_eq ▸ ht)
    have habs_sq := abs_norm_sq_sub_le hb hσ hβ hf hg p
    rw [htp_norm, ← mul_assoc, hinv_diff]
    calc |‖f p‖ ^ 2 - ‖g p‖ ^ 2| / (‖g p‖ * (‖f p‖ + ‖g p‖)) * ‖f (p + ξ)‖
        ≤ B / (‖g p‖ * (‖f p‖ + ‖g p‖)) * linftyNormOn I f :=
          mul_le_mul (div_le_div_of_nonneg_right habs_sq (by positivity)) hfx_le
            (norm_nonneg _) (div_nonneg hB_nonneg (by positivity))
      _ = ‖g p‖⁻¹ * (linftyNormOn I f / (‖f p‖ + ‖g p‖)) * B := by
          field_simp [hgp_pos.ne', (add_pos hfp_pos hgp_pos).ne']
  have hsecond :
      ‖g p‖⁻¹ * ‖tensorProd f (-ξ) p - tensorProd g (-ξ) p‖ ≤
        ‖g p‖⁻¹ * Real.exp (r ^ 2 / (4 * σ ^ 2)) * B := by
    have htp := norm_tensorProd_sub_le hb hσ hβ hf hg (-ξ) p
    have hexp_le : Real.exp ((-ξ) ^ 2 / (4 * σ ^ 2)) ≤ Real.exp (r ^ 2 / (4 * σ ^ 2)) := by
      rw [neg_sq, Real.exp_le_exp]
      have hsq : ξ ^ 2 ≤ r ^ 2 := by
        rw [← sq_abs ξ]
        exact pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs 2
      exact div_le_div_of_nonneg_right hsq (by positivity)
    calc ‖g p‖⁻¹ * ‖tensorProd f (-ξ) p - tensorProd g (-ξ) p‖
        ≤ ‖g p‖⁻¹ * (Real.exp ((-ξ) ^ 2 / (4 * σ ^ 2)) * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hgp_pos.le)
          refine htp.trans_eq ?_; dsimp only [B]; ring
      _ ≤ ‖g p‖⁻¹ * (Real.exp (r ^ 2 / (4 * σ ^ 2)) * B) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le hB_nonneg) (inv_nonneg.mpr hgp_pos.le)
      _ = ‖g p‖⁻¹ * Real.exp (r ^ 2 / (4 * σ ^ 2)) * B := by ring
  rw [ht_eq, hphase_eq]
  calc ‖((‖f p‖ : ℂ)⁻¹) * tensorProd f (-ξ) p - ((‖g p‖ : ℂ)⁻¹) * tensorProd g (-ξ) p‖
      ≤ |‖f p‖⁻¹ - ‖g p‖⁻¹| * ‖tensorProd f (-ξ) p‖ +
          ‖g p‖⁻¹ * ‖tensorProd f (-ξ) p - tensorProd g (-ξ) p‖ := htri
    _ ≤ ‖g p‖⁻¹ * (linftyNormOn I f / (‖f p‖ + ‖g p‖)) * B +
          ‖g p‖⁻¹ * Real.exp (r ^ 2 / (4 * σ ^ 2)) * B := add_le_add hfirst hsecond
    _ = ζ * B := by dsimp only [ζ]; ring

/-- Gabor STFT specialization of Theorem 4.1 (`A = Matrix.SpecialLinearGroup.fourierMatrix`). -/
theorem local_stability_gabor {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f g : ℝ → ℂ}
    (hf : MemShiftInvariantInfty σ β f) (hg : MemShiftInvariantInfty σ β g)
    {p r : ℝ} (hfp : f p ≠ 0) (hgp : g p ≠ 0) (hr : 0 < r) :
    let I := Set.Icc (p - r) (p + r)
    let ζ := ‖g p‖⁻¹ * (linftyNormOn I f / (‖f p‖ + ‖g p‖) + Real.exp (r ^ 2 / (4 * σ ^ 2)))
    phaseDistOn I f g ≤
      Real.sqrt 2 * ζ * stabilityConst σ β *
        mixedNorm (β / 2)
          (fun x s ↦ ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) f x s‖ ^ 2 -
            ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) g x s‖ ^ 2) := by
  have hb : (0 : ℝ) < Matrix.SpecialLinearGroup.fourierMatrix 0 1 := by simp
  have h := local_stability_stlct hb hσ hβ hf hg hfp hgp hr
  have hfn : stlctSqDiff Matrix.SpecialLinearGroup.fourierMatrix σ f g =
      fun x s ↦ ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) f x s‖ ^ 2 -
        ‖Gabor.stftFun (fun u : ℝ ↦ (gaussianGen σ u : ℂ)) g x s‖ ^ 2 := by
    funext x s
    rw [stlctSqDiff_apply, chirpMod_fourierMatrix, stlct_gabor_norm, stlct_gabor_norm]
  rwa [hfn] at h

end Papers.arxiv_2605_07842
