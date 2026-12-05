module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Vali Siadat, Wilfredo Urbina-Romero,
   "Notes on Orlicz Spaces and Interpolation", arXiv:2610.38455,
   https://arxiv.org/abs/2610.38455v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrliczSobolev.Duality
public import PaperLib.Probability.MarkovProcess.SuperPoincare
public import Papers.arxiv_2610_38455.YoungBanach

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2610_38455.DualityReflexivity

/-!
# Landau's Orlicz Duality Theorems, Asymptotic $\Delta_2$, and Orlicz Classes

Formalization of the remainder of Subsection 2.1 of M. Vali Siadat & W. Urbina-Romero,
*Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`, `OrliczSpacesVali.tex`,
lines 529–649).

## Main declarations

* `Papers.arxiv_2610_38455.convexOn_integral_of_monotone`:
  convexity of `x ↦ ∫ u in a..x, φ u` for monotone `φ`.
* `Papers.arxiv_2610_38455.abs_integral_mul_le_paperOrliczNorm_mul_max_one_modular`:
  `‖x‖_{(L^Φ)} max(1, ρ_Ψ(y))` pairing bound.
* `Papers.arxiv_2610_38455.integral_div_paperOrliczNorm_le_one`:
  unit-ball modular bound for `x / ‖x‖_{(L^Φ)}`.
* `Papers.arxiv_2610_38455.landau_memOrlicz_of_forall_integrable`:
  Landau Theorem part (i), membership in `L^Ψ` from pairing against all `L^Φ`.
* `Papers.arxiv_2610_38455.landau_uniform_boundedness_norm`,
  `Papers.arxiv_2610_38455.landau_uniform_boundedness_modular`:
  repaired `O(1)` uniform boundedness versions of Landau parts (ii)–(iii).
* `Papers.arxiv_2610_38455.landau_little_o_counterexample`:
  explicit constant-`1` counterexample on `(0, 1]` refuting the `o(1)` claims in parts (ii)–(iii).
* `Papers.arxiv_2610_38455.landau_memOrlicz_of_modular_ball_integrable`:
  Landau Theorem part (iv), membership in `L^Φ` from pairing against the `Ψ`-modular unit ball.
* `Papers.arxiv_2610_38455.InPaperOrliczClass`,
  `Papers.arxiv_2610_38455.orliczClass_eq_orliczSpace_of_asymptotic_delta2`:
  equivalence of the Orlicz class and Orlicz space on finite measures under asymptotic `Δ₂`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (§2.1, lines 529–649):
* Convexity theorem (`OrliczSpacesVali.tex:529-532`): `convexOn_integral_of_monotone`.
* Orlicz-norm pairing & unit-ball lemmas (`OrliczSpacesVali.tex:545-574`):
  `abs_integral_mul_le_paperOrliczNorm_mul_max_one_modular`, `integral_div_paperOrliczNorm_le_one`.
* Landau Theorem (`OrliczSpacesVali.tex:576-629`):
  `landau_memOrlicz_of_forall_integrable`, `landau_uniform_boundedness_norm`,
  `landau_uniform_boundedness_modular`, `landau_little_o_counterexample`,
  `landau_memOrlicz_of_modular_ball_integrable`.
* Asymptotic `Δ₂` equivalence (`OrliczSpacesVali.tex:631-649`):
  `InPaperOrliczClass`, `orliczClass_eq_orliczSpace_of_asymptotic_delta2`.

## Formalization Notes

* Landau Theorem parts (ii)–(iii) (`OrliczSpacesVali.tex:579-581`): The source states
  `‖y_n‖_Ψ = o(1)` and `∫_a^b Ψ(θ |y_n|) dt = o(1)`, whereas the uniform boundedness argument
  (lines 620–624) yields uniform `O(1)` bounds `‖y_n‖_Ψ ≤ M` and `∫ Ψ(θ |y_n|) ≤ 1`. On `(0, 1]`,
  the constant sequence `y_n(t) = 1` satisfies all pointwise boundedness hypotheses while having
  constant positive Luxemburg norm and positive modular (`landau_little_o_counterexample`).
* Landau Theorem part (iv) (`OrliczSpacesVali.tex:582-583`): Prints `‖x‖_Φ ≤ ∞` for
  `‖x‖_Φ < ∞` (`x ∈ L^Φ`).
* Asymptotic `Δ₂` proof (`OrliczSpacesVali.tex:645`): Prints `C ∫_Ω Φ(2θ|x|) dμ` for
  `C ∫_Ω Φ(θ|x|) dμ` on the right-hand side.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_38455

section ConvexityAndOrliczModularBounds

private lemma convex_integral_of_monotone_le {φ : ℝ → ℝ} (hφ : Monotone φ) (a : ℝ)
    {x y c₁ c₂ : ℝ} (hxy : x ≤ y) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) :
    ∫ u in a..(c₁ * x + c₂ * y), φ u ≤
      c₁ * (∫ u in a..x, φ u) + c₂ * (∫ u in a..y, φ u) := by
  set z := c₁ * x + c₂ * y
  have hxz : x ≤ z := by
    have hcx : x = c₁ * x + c₂ * x := by rw [← add_mul, hsum, one_mul]
    linarith [mul_le_mul_of_nonneg_left hxy hc₂]
  have hzy : z ≤ y := by
    have hcy : y = c₁ * y + c₂ * y := by rw [← add_mul, hsum, one_mul]
    linarith [mul_le_mul_of_nonneg_left hxy hc₁]
  have hInt : ∀ p q : ℝ, IntervalIntegrable φ volume p q := fun p q ↦ hφ.intervalIntegrable
  have hsplit₁ : ∫ u in a..z, φ u = (∫ u in a..x, φ u) + (∫ u in x..z, φ u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hInt a x) (hInt x z)).symm
  have hsplit₂ : ∫ u in a..y, φ u = (∫ u in a..z, φ u) + (∫ u in z..y, φ u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hInt a z) (hInt z y)).symm
  have hle_left : ∫ u in x..z, φ u ≤ (z - x) * φ z := by
    calc ∫ u in x..z, φ u ≤ ∫ _u in x..z, φ z :=
          intervalIntegral.integral_mono_on hxz (hInt x z) intervalIntegrable_const
            fun u hu ↦ hφ hu.2
      _ = (z - x) * φ z := by simp
  have hle_right : (y - z) * φ z ≤ ∫ u in z..y, φ u := by
    calc (y - z) * φ z = ∫ _u in z..y, φ z := by simp
      _ ≤ ∫ u in z..y, φ u :=
          intervalIntegral.integral_mono_on hzy intervalIntegrable_const (hInt z y)
            fun u hu ↦ hφ hu.1
  have hzx : z - x = c₂ * (y - x) := by
    calc z - x = c₁ * x + c₂ * y - (c₁ + c₂) * x := by rw [hsum, one_mul]
      _ = c₂ * (y - x) := by ring
  have hyz : y - z = c₁ * (y - x) := by
    calc y - z = (c₁ + c₂) * y - (c₁ * x + c₂ * y) := by rw [hsum, one_mul]
      _ = c₁ * (y - x) := by ring
  have hdiff : c₁ * (∫ u in x..z, φ u) ≤ c₂ * (∫ u in z..y, φ u) := by
    calc c₁ * (∫ u in x..z, φ u) ≤ c₁ * ((z - x) * φ z) :=
          mul_le_mul_of_nonneg_left hle_left hc₁
      _ = c₂ * ((y - z) * φ z) := by rw [hzx, hyz]; ring
      _ ≤ c₂ * (∫ u in z..y, φ u) := mul_le_mul_of_nonneg_left hle_right hc₂
  calc ∫ u in a..z, φ u
      = (c₁ + c₂) * (∫ u in a..z, φ u) := by rw [hsum, one_mul]
    _ = c₁ * ((∫ u in a..x, φ u) + (∫ u in x..z, φ u)) +
          c₂ * ((∫ u in a..y, φ u) - (∫ u in z..y, φ u)) := by
        rw [← hsplit₁, hsplit₂]; ring
    _ = c₁ * (∫ u in a..x, φ u) + c₂ * (∫ u in a..y, φ u) +
          (c₁ * (∫ u in x..z, φ u) - c₂ * (∫ u in z..y, φ u)) := by ring
    _ ≤ c₁ * (∫ u in a..x, φ u) + c₂ * (∫ u in a..y, φ u) := by linarith

/-- If `φ : ℝ → ℝ` is monotone nondecreasing, then `x ↦ ∫ u in a..x, φ u` is convex on `ℝ`. -/
theorem convexOn_integral_of_monotone {φ : ℝ → ℝ} (hφ : Monotone φ) (a : ℝ) :
    ConvexOn ℝ univ (fun x ↦ ∫ u in a..x, φ u) := by
  refine ⟨convex_univ, fun x _ y _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact convex_integral_of_monotone_le hφ a hxy hc₁ hc₂ hsum
  · rw [add_comm (c₁ * x), add_comm (c₁ * (∫ u in a..x, φ u))]
    exact convex_integral_of_monotone_le hφ a hyx hc₂ hc₁ (by linarith)

/-- On any measure space `(α, μ)`, `|∫ t, x t * y t ∂μ| ≤ paperOrliczNorm Φ x μ * max 1 ρ`, where
`ρ = (orliczModular (toYoungFunction (nComplement Φ)) y μ).toReal`. -/
theorem abs_integral_mul_le_paperOrliczNorm_mul_max_one_modular {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {x y : α → ℝ}
    (hx : MemOrlicz (toYoungFunction Φ) x μ) (hy : AEStronglyMeasurable y μ)
    (hρ : orliczModular (toYoungFunction (nComplement Φ)) y μ < ∞) :
    |∫ t, x t * y t ∂μ| ≤
      paperOrliczNorm Φ x μ *
        max 1 (orliczModular (toYoungFunction (nComplement Φ)) y μ).toReal := by
  set Ψ := toYoungFunction (nComplement Φ)
  set ρ := orliczModular Ψ y μ
  have he_lt : eOrliczDualNorm Ψ x μ < ∞ := by
    have h1 :=
      eOrliczDualNorm_le_two_mul_eLuxemburgNorm_youngComplement hΦ.nComplement.isYoungFunction
        hx.aestronglyMeasurable
    rw [← toYoungFunction_nComplement hΦ.nComplement, hΦ.nComplement_nComplement] at h1
    exact h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hx.eLuxemburgNorm_lt_top)
  have hprod_le : ∫⁻ t, ‖x t‖ₑ * ‖y t‖ₑ ∂μ ≤ eOrliczDualNorm Ψ x μ * max 1 ρ := by
    rcases le_or_gt ρ 1 with hρ1 | hρ1
    · have hle : ∫⁻ t, ‖y t‖ₑ * ‖x t‖ₑ ∂μ ≤ eOrliczDualNorm Ψ x μ := by
        rw [eOrliczDualNorm_def]
        exact le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hρ1 le_rfl))
      have hcomm : ∫⁻ t, ‖x t‖ₑ * ‖y t‖ₑ ∂μ = ∫⁻ t, ‖y t‖ₑ * ‖x t‖ₑ ∂μ :=
        lintegral_congr fun _ ↦ mul_comm _ _
      calc ∫⁻ t, ‖x t‖ₑ * ‖y t‖ₑ ∂μ = ∫⁻ t, ‖y t‖ₑ * ‖x t‖ₑ ∂μ := hcomm
        _ ≤ eOrliczDualNorm Ψ x μ := hle
        _ = eOrliczDualNorm Ψ x μ * 1 := (mul_one _).symm
        _ ≤ eOrliczDualNorm Ψ x μ * max 1 ρ :=
            mul_le_mul_of_nonneg_left (le_max_left 1 ρ) zero_le
    · lift ρ to ℝ≥0 using hρ.ne with r hr
      have hr1 : 1 < r := by exact_mod_cast hρ1
      have hr0 : 0 < r := zero_lt_one.trans hr1
      let y₀ : α → ℝ := fun t ↦ (r : ℝ)⁻¹ * y t
      have hy₀_meas : AEStronglyMeasurable y₀ μ := hy.const_mul (r : ℝ)⁻¹
      have hy₀_mod : orliczModular Ψ y₀ μ ≤ 1 := by
        rw [orliczModular_def]
        have hpt : ∀ t, Ψ ‖y₀ t‖₊ ≤ ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * Ψ ‖y t‖₊ := fun t ↦ by
          have hnn : ‖y₀ t‖₊ = r⁻¹ * ‖y t‖₊ := by
            ext; simp [y₀, Real.norm_eq_abs]
          dsimp only [Ψ]
          rw [hnn]
          exact hΦ.nComplement.isYoungFunction.map_mul_le (inv_le_one_of_one_le₀ hr1.le) ‖y t‖₊
        refine (lintegral_mono hpt).trans ?_
        have hmeas_Ψ : AEMeasurable (fun a ↦ toYoungFunction (nComplement Φ) ‖y a‖₊) μ :=
          hΦ.nComplement.isYoungFunction.measurable.comp_aemeasurable hy.nnNorm.aemeasurable
        dsimp only [Ψ]
        rw [lintegral_const_mul'' _ hmeas_Ψ, ← orliczModular_def]
        change ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * ρ ≤ 1
        rw [← hr, ← ENNReal.coe_mul, ENNReal.coe_le_one_iff, inv_mul_cancel₀ hr0.ne']
      have hle : ∫⁻ t, ‖y₀ t‖ₑ * ‖x t‖ₑ ∂μ ≤ eOrliczDualNorm Ψ x μ := by
        rw [eOrliczDualNorm_def]
        exact le_iSup_of_le y₀ (le_iSup_of_le hy₀_meas (le_iSup_of_le hy₀_mod le_rfl))
      have hscale : ∫⁻ t, ‖x t‖ₑ * ‖y t‖ₑ ∂μ = (r : ℝ≥0∞) * ∫⁻ t, ‖y₀ t‖ₑ * ‖x t‖ₑ ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        refine lintegral_congr fun t ↦ ?_
        have h1 : ‖y t‖ₑ = (r : ℝ≥0∞) * ‖y₀ t‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs]
          simp only [y₀, abs_mul, abs_of_nonneg (inv_nonneg.2 r.coe_nonneg)]
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul r.coe_nonneg,
            mul_inv_cancel_left₀ (NNReal.coe_pos.2 hr0).ne']
        rw [h1]; ring
      have h1 : ∫⁻ t, ‖x t‖ₑ * ‖y t‖ₑ ∂μ ≤ eOrliczDualNorm Ψ x μ * (r : ℝ≥0∞) := by
        rw [hscale, mul_comm (r : ℝ≥0∞)]
        exact mul_le_mul_of_nonneg_right hle zero_le
      have h2 : eOrliczDualNorm Ψ x μ * (r : ℝ≥0∞) ≤ eOrliczDualNorm Ψ x μ * max 1 (r : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_left (le_max_right 1 _) zero_le
      exact h1.trans h2
  have hfin_prod : ∫⁻ t, ‖x t * y t‖ₑ ∂μ < ∞ := by
    have hpt : (fun t ↦ ‖x t * y t‖ₑ) = fun t ↦ ‖x t‖ₑ * ‖y t‖ₑ := funext fun t ↦ eNorm_mul _ _
    rw [hpt]
    exact hprod_le.trans_lt (ENNReal.mul_lt_top he_lt (max_lt ENNReal.one_lt_top hρ))
  have hint : Integrable (fun t ↦ x t * y t) μ :=
    ⟨hx.aestronglyMeasurable.mul hy, hfin_prod⟩
  have hnorm_e : ENNReal.ofReal |∫ t, x t * y t ∂μ| ≤ eOrliczDualNorm Ψ x μ * max 1 ρ := by
    rw [← Real.norm_eq_abs, ofReal_norm]
    calc ‖∫ t, x t * y t ∂μ‖ₑ ≤ ∫⁻ t, ‖x t * y t‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ t, ‖x t‖ₑ * ‖y t‖ₑ ∂μ := lintegral_congr fun t ↦ eNorm_mul _ _
      _ ≤ eOrliczDualNorm Ψ x μ * max 1 ρ := hprod_le
  have hrhs_ne : eOrliczDualNorm Ψ x μ * max 1 ρ ≠ ∞ :=
    ENNReal.mul_ne_top he_lt.ne (max_lt ENNReal.one_lt_top hρ).ne
  have htoReal := ENNReal.toReal_mono hrhs_ne hnorm_e
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_max ENNReal.one_ne_top hρ.ne, ENNReal.toReal_one] at htoReal
  simpa only [paperOrliczNorm_def, orliczDualNorm_def] using htoReal

/-- On any measure space `(α, μ)`, if `x` lies in `MemOrlicz (toYoungFunction Φ)` with
`0 < paperOrliczNorm Φ x μ`, then `∫⁻ t, toYoungFunction Φ (‖x t‖₊ / ‖x‖_{(L^Φ)}) ∂μ ≤ 1`. -/
theorem integral_div_paperOrliczNorm_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {x : α → ℝ}
    (hx : MemOrlicz (toYoungFunction Φ) x μ) (hxpos : 0 < paperOrliczNorm Φ x μ) :
    ∫⁻ t, toYoungFunction Φ (‖x t‖₊ / ⟨paperOrliczNorm Φ x μ, hxpos.le⟩) ∂μ ≤ 1 := by
  let c : ℝ≥0 := ⟨paperOrliczNorm Φ x μ, hxpos.le⟩
  have hc : 0 < c := hxpos
  have hlux := (luxemburgNorm_le_paperOrliczNorm_le_two_mul hΦ hx).1
  have he_le : eLuxemburgNorm (toYoungFunction Φ) x μ ≤ (c : ℝ≥0∞) := by
    rw [MeasureTheory.luxemburgNorm_def] at hlux
    rw [← ENNReal.ofReal_toReal hx.eLuxemburgNorm_lt_top.ne, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hlux
  exact (eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hx.aestronglyMeasurable hc).1 he_le

end ConvexityAndOrliczModularBounds

section LandauTheorems

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

/-- If `μ` is `σ`-finite, `y` is a.e. strongly measurable, and `x * y` is integrable for every
`x ∈ OrliczSpace ℝ Φ μ`, then `MemOrlicz (toYoungFunction (nComplement Φ)) y μ`. -/
theorem landau_memOrlicz_of_forall_integrable [SigmaFinite μ] {y : α → ℝ}
    (hy_meas : AEStronglyMeasurable y μ)
    (hint : ∀ x : OrliczSpace ℝ Φ μ, Integrable (fun t ↦ x t * y t) μ) :
    MemOrlicz (toYoungFunction (nComplement Φ)) y μ := by
  let ym : α → ℝ := hy_meas.aemeasurable.mk y
  have hym_meas : Measurable ym := hy_meas.aemeasurable.measurable_mk
  have hym_ae : y =ᵐ[μ] ym := hy_meas.aemeasurable.ae_eq_mk
  let A : ℕ → Set α := fun n ↦ spanningSets μ n ∩ {t | |ym t| ≤ (n : ℝ)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (measurableSet_spanningSets μ n).inter
      (measurableSet_le (continuous_abs.measurable.comp hym_meas) measurable_const)
  let yn : ℕ → α → ℝ := fun n t ↦ (A n).indicator ym t
  have hyn_meas : ∀ n, AEStronglyMeasurable (yn n) μ := fun n ↦
    (hym_meas.indicator (hA_meas n)).aestronglyMeasurable
  have hyn_mem : ∀ n, MemOrlicz (toYoungFunction (nComplement Φ)) (yn n) μ := fun n ↦ by
    refine memOrlicz_iff.2 ⟨hyn_meas n,
      eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.out.nComplement.isYoungFunction ?_⟩
    rw [orliczModular_def]
    have hpt : ∀ t, toYoungFunction (nComplement Φ) ‖yn n t‖₊ ≤
        (A n).indicator (fun _ ↦ ENNReal.ofReal (nComplement Φ (n : ℝ))) t := fun t ↦ by
      by_cases ht : t ∈ A n
      · rw [indicator_of_mem ht, toYoungFunction_apply]
        refine ENNReal.ofReal_le_ofReal (hΦ.out.nComplement.strictMonoOn_Ici.monotoneOn
          (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 (Nat.cast_nonneg n)) ?_)
        simpa [yn, indicator_of_mem ht, Real.norm_eq_abs] using ht.2
      · simp [yn, indicator_of_notMem ht, hΦ.out.nComplement.map_zero]
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_indicator (hA_meas n), setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n))
  let gn : ℕ → OrliczSpace ℝ (nComplement Φ) μ := fun n ↦ (hyn_mem n).toOrliczSpace (yn n)
  let un : ℕ → StrongDual ℝ (OrliczSpace ℝ Φ μ) := fun n ↦ dualFunctionalOfComplement (gn n)
  have hpt_bd : ∀ x : OrliczSpace ℝ Φ μ, ∃ C : ℝ, ∀ n, ‖un n x‖ ≤ C := fun x ↦ by
    refine ⟨∫ t, |x t * y t| ∂μ, fun n ↦ ?_⟩
    rw [Real.norm_eq_abs, dualFunctionalOfComplement_apply]
    have h1 : |∫ t, ⟪x t, gn n t⟫ ∂μ| ≤ ∫ t, |⟪x t, gn n t⟫| ∂μ := abs_integral_le_integral_abs
    have h2 : ∫ t, |⟪x t, gn n t⟫| ∂μ ≤ ∫ t, |x t * y t| ∂μ := by
      refine integral_mono_ae (OrliczSpace.integrable_inner x (gn n)).abs (hint x).abs ?_
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace (hyn_mem n), hym_ae] with t hgt hyt
      change |gn n t * x t| ≤ |x t * y t|
      have hgt' : gn n t = yn n t := hgt
      rw [mul_comm, hgt', abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [hyt]
      by_cases ht : t ∈ A n
      · simp [yn, ht]
      · simp [yn, ht]
    exact h1.trans h2
  obtain ⟨M, hM⟩ := banach_steinhaus hpt_bd
  let R : ℝ≥0 := ⟨max M 1, by positivity⟩
  have hR_pos : 0 < R := NNReal.coe_pos.1 (lt_max_of_lt_right zero_lt_one)
  have hyn_mod : ∀ n,
      ∫⁻ t, toYoungFunction (nComplement Φ) (‖yn n t‖₊ / R) ∂μ ≤ 1 := fun n ↦ by
    have hnorm : ‖gn n‖ ≤ (R : ℝ) :=
      (norm_le_norm_dualFunctionalOfComplement (gn n)).trans
        ((hM n).trans (le_max_left M 1))
    have helux : eLuxemburgNorm (toYoungFunction (nComplement Φ)) (yn n) μ ≤ (R : ℝ≥0∞) := by
      rw [eLuxemburgNorm_congr_ae (OrliczSpace.coeFn_toOrliczSpace (hyn_mem n)).symm,
        ← OrliczSpace.enorm_def, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hnorm
    exact (eLuxemburgNorm_le_coe_iff hΦ.out.nComplement.isYoungFunction (hyn_meas n) hR_pos).1 helux
  have hym_mod : ∫⁻ t, toYoungFunction (nComplement Φ) (‖ym t‖₊ / R) ∂μ ≤ 1 := by
    have htend : ∀ t, Tendsto (fun n ↦ toYoungFunction (nComplement Φ) (‖yn n t‖₊ / R))
        atTop (𝓝 (toYoungFunction (nComplement Φ) (‖ym t‖₊ / R))) := fun t ↦ by
      obtain ⟨n₁, hn₁⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ t)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt |ym t|
      refine tendsto_atTop_of_eventually_const (i₀ := max n₁ n₂) fun n hn ↦ ?_
      have hmem : t ∈ A n :=
        ⟨monotone_spanningSets μ (le_trans (le_max_left n₁ n₂) hn) hn₁,
          hn₂.le.trans (by exact_mod_cast le_trans (le_max_right n₁ n₂) hn)⟩
      simp [yn, hmem]
    have hm : ∀ n, Measurable fun t ↦ toYoungFunction (nComplement Φ) (‖yn n t‖₊ / R) := fun n ↦
      hΦ.out.nComplement.isYoungFunction.measurable.comp
        ((hym_meas.indicator (hA_meas n)).nnNorm.div_const R)
    calc ∫⁻ t, toYoungFunction (nComplement Φ) (‖ym t‖₊ / R) ∂μ
        = ∫⁻ t, Filter.atTop.liminf
            (fun n ↦ toYoungFunction (nComplement Φ) (‖yn n t‖₊ / R)) ∂μ :=
          lintegral_congr fun t ↦ (htend t).liminf_eq.symm
      _ ≤ Filter.atTop.liminf
            (fun n ↦ ∫⁻ t, toYoungFunction (nComplement Φ) (‖yn n t‖₊ / R) ∂μ) :=
          lintegral_liminf_le hm
      _ ≤ 1 := liminf_le_of_frequently_le (Eventually.of_forall hyn_mod).frequently
            (by isBoundedDefault)
  have hym_lux : eLuxemburgNorm (toYoungFunction (nComplement Φ)) ym μ < ∞ :=
    ((eLuxemburgNorm_le_coe_iff hΦ.out.nComplement.isYoungFunction
      hym_meas.aestronglyMeasurable hR_pos).2 hym_mod).trans_lt ENNReal.coe_lt_top
  exact (memOrlicz_iff.2 ⟨hym_meas.aestronglyMeasurable, hym_lux⟩).congr_ae hym_ae.symm

/-- If `μ` is `σ`-finite and a sequence `y : ℕ → α → ℝ` of a.e. strongly measurable functions
yields bounded pairing integrals against every `x ∈ OrliczSpace ℝ Φ μ`, then each `y n` lies in
`MemOrlicz (toYoungFunction (nComplement Φ)) · μ` and `n ↦ luxemburgNorm (nComplement Φ) (y n) μ`
is uniformly bounded. -/
theorem landau_uniform_boundedness_norm [SigmaFinite μ] {y : ℕ → α → ℝ}
    (hy_meas : ∀ n, AEStronglyMeasurable (y n) μ)
    (hy_int : ∀ n (x : OrliczSpace ℝ Φ μ), Integrable (fun t ↦ x t * y n t) μ)
    (hbd : ∀ x : OrliczSpace ℝ Φ μ, ∃ M : ℝ, ∀ n, |∫ t, x t * y n t ∂μ| ≤ M) :
    (∀ n, MemOrlicz (toYoungFunction (nComplement Φ)) (y n) μ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, MeasureTheory.luxemburgNorm (nComplement Φ) (y n) μ ≤ C := by
  have hy_mem : ∀ n, MemOrlicz (toYoungFunction (nComplement Φ)) (y n) μ := fun n ↦
    landau_memOrlicz_of_forall_integrable (hy_meas n) (hy_int n)
  let gn : ℕ → OrliczSpace ℝ (nComplement Φ) μ := fun n ↦ (hy_mem n).toOrliczSpace (y n)
  let un : ℕ → StrongDual ℝ (OrliczSpace ℝ Φ μ) := fun n ↦ dualFunctionalOfComplement (gn n)
  have hpt : ∀ x : OrliczSpace ℝ Φ μ, ∃ C : ℝ, ∀ n, ‖un n x‖ ≤ C := fun x ↦ by
    obtain ⟨M, hM⟩ := hbd x
    refine ⟨M, fun n ↦ ?_⟩
    rw [Real.norm_eq_abs, dualFunctionalOfComplement_apply]
    have heq : ∫ t, ⟪x t, gn n t⟫ ∂μ = ∫ t, x t * y n t ∂μ := by
      refine integral_congr_ae ((OrliczSpace.coeFn_toOrliczSpace (hy_mem n)).mono fun t ht ↦ ?_)
      change gn n t * x t = x t * y n t
      rw [ht, mul_comm]
    rw [heq]
    exact hM n
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨hy_mem, max C 0, le_max_right C 0, fun n ↦ ?_⟩
  calc MeasureTheory.luxemburgNorm (nComplement Φ) (y n) μ
      = ‖gn n‖ := (OrliczSpace.norm_toOrliczSpace (hy_mem n)).symm
    _ ≤ ‖un n‖ := norm_le_norm_dualFunctionalOfComplement (gn n)
    _ ≤ C := hC n
    _ ≤ max C 0 := le_max_left C 0

/-- Under the hypotheses of `landau_uniform_boundedness_norm`, there exists `θ > 0` such that the
modulars `orliczModular (toYoungFunction (nComplement Φ)) (fun t ↦ θ * y n t) μ` are uniformly
bounded by `1`. -/
theorem landau_uniform_boundedness_modular [SigmaFinite μ] {y : ℕ → α → ℝ}
    (hy_meas : ∀ n, AEStronglyMeasurable (y n) μ)
    (hy_int : ∀ n (x : OrliczSpace ℝ Φ μ), Integrable (fun t ↦ x t * y n t) μ)
    (hbd : ∀ x : OrliczSpace ℝ Φ μ, ∃ M : ℝ, ∀ n, |∫ t, x t * y n t ∂μ| ≤ M) :
    ∃ θ : ℝ≥0, 0 < θ ∧
      ∀ n, orliczModular (toYoungFunction (nComplement Φ)) (fun t ↦ (θ : ℝ) * y n t) μ ≤ 1 := by
  obtain ⟨hy_mem, C, _, hC⟩ := landau_uniform_boundedness_norm hy_meas hy_int hbd
  let K : ℝ≥0 := ⟨max C 1, by positivity⟩
  have hK : 0 < K := NNReal.coe_pos.1 (lt_max_of_lt_right zero_lt_one)
  refine ⟨K⁻¹, inv_pos.2 hK, fun n ↦ ?_⟩
  have hCn : (eLuxemburgNorm (toYoungFunction (nComplement Φ)) (y n) μ).toReal ≤ (K : ℝ) := by
    calc (eLuxemburgNorm (toYoungFunction (nComplement Φ)) (y n) μ).toReal
        = MeasureTheory.luxemburgNorm (nComplement Φ) (y n) μ :=
          (MeasureTheory.luxemburgNorm_def (nComplement Φ) (y n) μ).symm
      _ ≤ C := hC n
      _ ≤ max C 1 := le_max_left C 1
  have helux : eLuxemburgNorm (toYoungFunction (nComplement Φ)) (y n) μ ≤ (K : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal (hy_mem n).eLuxemburgNorm_lt_top.ne, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hCn
  have hmod := (eLuxemburgNorm_le_coe_iff hΦ.out.nComplement.isYoungFunction (hy_meas n) hK).1 helux
  refine (le_of_eq ?_).trans hmod
  rw [orliczModular_def]
  refine lintegral_congr fun t ↦ ?_
  have hnn : ‖(K⁻¹ : ℝ≥0) * y n t‖₊ = ‖y n t‖₊ / K := by
    ext
    simp [Real.norm_eq_abs, div_eq_inv_mul]
  rw [hnn]

end LandauTheorems

/-- On `(Ioc 0 1, volume)`, the constant sequence `y n _ = 1` yields pointwise bounded pairing
integrals against every `x ∈ OrliczSpace ℝ Φ μ` for any $N$-function `Φ`, while neither
`luxemburgNorm (nComplement Φ) (y n) μ` nor
`orliczModular (toYoungFunction (nComplement Φ)) (θ • y n) μ` tends to `0` for any `θ > 0`. -/
theorem landau_little_o_counterexample (Φ : ℝ → ℝ) [hΦ : Fact (IsNFunction Φ)] :
    let μ : Measure ℝ := volume.restrict (Ioc 0 1)
    let y : ℕ → ℝ → ℝ := fun _ _ ↦ 1
    (∀ n (x : OrliczSpace (α := ℝ) ℝ Φ μ), Integrable (fun t ↦ x t * y n t) μ) ∧
      (∀ x : OrliczSpace (α := ℝ) ℝ Φ μ, ∃ M : ℝ, ∀ n, |∫ t, x t * y n t ∂μ| ≤ M) ∧
      ¬ Tendsto (fun n ↦ MeasureTheory.luxemburgNorm (nComplement Φ) (y n) μ) atTop (𝓝 0) ∧
      ∀ θ : ℝ, 0 < θ →
        ¬ Tendsto (fun n ↦ orliczModular (toYoungFunction (nComplement Φ))
          (fun t ↦ θ * y n t) μ) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let y : ℕ → ℝ → ℝ := fun _ _ ↦ 1
  have hμ1 : μ univ = 1 := by simp [μ]
  have hfin : IsFiniteMeasure μ := ⟨by simp [hμ1]⟩
  have h1_mem : MemOrlicz (toYoungFunction (nComplement Φ)) (fun _ : ℝ ↦ (1 : ℝ)) μ := by
    refine memOrlicz_iff.2 ⟨aestronglyMeasurable_const,
      eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.out.nComplement.isYoungFunction ?_⟩
    rw [orliczModular_def, lintegral_const, hμ1, mul_one, toYoungFunction_apply]
    exact ENNReal.ofReal_lt_top
  let g₁ : OrliczSpace (α := ℝ) ℝ (nComplement Φ) μ := h1_mem.toOrliczSpace (fun _ ↦ 1)
  have hint : ∀ n (x : OrliczSpace (α := ℝ) ℝ Φ μ), Integrable (fun t ↦ x t * y n t) μ :=
    fun _ x ↦ (OrliczSpace.integrable_inner x g₁).congr
      ((OrliczSpace.coeFn_toOrliczSpace h1_mem).mono fun t ht ↦ by
        change g₁ t * x t = x t * 1
        rw [ht, mul_comm])
  have hbd : ∀ x : OrliczSpace (α := ℝ) ℝ Φ μ, ∃ M : ℝ, ∀ n, |∫ t, x t * y n t ∂μ| ≤ M :=
    fun x ↦ ⟨|∫ t, x t * 1 ∂μ|, fun _ ↦ le_rfl⟩
  have hnot_norm :
      ¬ Tendsto (fun n ↦ MeasureTheory.luxemburgNorm (nComplement Φ) (y n) μ) atTop (𝓝 0) := by
    have hconst : (fun n : ℕ ↦ MeasureTheory.luxemburgNorm (nComplement Φ) (y n) μ) =
        fun _ ↦ MeasureTheory.luxemburgNorm (nComplement Φ) (fun _ : ℝ ↦ (1 : ℝ)) μ := rfl
    rw [hconst, tendsto_const_nhds_iff]
    intro h0
    have h0' : eLuxemburgNorm (toYoungFunction (nComplement Φ)) (fun _ : ℝ ↦ (1 : ℝ)) μ = 0 := by
      rw [MeasureTheory.luxemburgNorm_def] at h0
      exact ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right h1_mem.eLuxemburgNorm_lt_top.ne
    have hae0 : (fun _ : ℝ ↦ (1 : ℝ)) =ᵐ[μ] 0 :=
      (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.out.nComplement.isYoungFunction
        aestronglyMeasurable_const).1 h0'
    have hμ0 : μ univ = 0 := measure_mono_null (fun t _ ↦ by simp) (ae_iff.1 hae0)
    rw [hμ1] at hμ0
    exact one_ne_zero hμ0
  have hnot_mod : ∀ θ : ℝ, 0 < θ →
      ¬ Tendsto (fun n ↦ orliczModular (toYoungFunction (nComplement Φ))
        (fun t ↦ θ * y n t) μ) atTop (𝓝 0) := fun θ hθ ↦ by
    have hval : orliczModular (toYoungFunction (nComplement Φ))
        (fun _ : ℝ ↦ θ * (1 : ℝ)) μ = ENNReal.ofReal (nComplement Φ θ) := by
      rw [orliczModular_def, lintegral_const, hμ1, mul_one, toYoungFunction_apply]
      simp [abs_of_pos hθ]
    simp_rw [y, hval, tendsto_const_nhds_iff, ENNReal.ofReal_eq_zero, not_le]
    exact hΦ.out.nComplement.pos_of_ne_zero hθ.ne'
  exact ⟨hint, hbd, hnot_norm, hnot_mod⟩

section LandauPartIV

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]

/-- On a `σ`-finite measure space `(α, μ)`, if `x` is a.e. strongly measurable and `x * y` is
integrable for every a.e. strongly measurable `y` in the `nComplement Φ` modular unit ball, then
`MemOrlicz (toYoungFunction Φ) x μ`. -/
theorem landau_memOrlicz_of_modular_ball_integrable [SigmaFinite μ] {x : α → ℝ}
    (hx_meas : AEStronglyMeasurable x μ)
    (hint : ∀ y : α → ℝ, AEStronglyMeasurable y μ →
      orliczModular (toYoungFunction (nComplement Φ)) y μ ≤ 1 →
      Integrable (fun t ↦ x t * y t) μ) :
    MemOrlicz (toYoungFunction Φ) x μ := by
  have hint_sp : ∀ g : OrliczSpace ℝ (nComplement Φ) μ, Integrable (fun t ↦ g t * x t) μ := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg0
    · refine (integrable_zero α ℝ μ).congr
        ((OrliczSpace.coeFn_zero (E := ℝ) (Φ := nComplement Φ) (μ := μ)).symm.mono fun t ht ↦ ?_)
      simp only [Pi.zero_apply] at ht ⊢
      rw [← ht, zero_mul]
    · have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.2 hg0
      let c : ℝ≥0 := ⟨‖g‖, hnorm_pos.le⟩
      have hc : 0 < c := hnorm_pos
      have helux : eLuxemburgNorm (toYoungFunction (nComplement Φ)) (g : α → ℝ) μ ≤ (c : ℝ≥0∞) := by
        rw [← OrliczSpace.enorm_def g, ← ofReal_norm g]
        exact le_of_eq (by
          change ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞)
          exact ENNReal.ofReal_coe_nnreal)
      have hmod :
          orliczModular (toYoungFunction (nComplement Φ)) (fun t ↦ (c : ℝ)⁻¹ * g t) μ ≤ 1 := by
        rw [orliczModular_def]
        have h1 := (eLuxemburgNorm_le_coe_iff hΦ.out.nComplement.isYoungFunction
          (OrliczSpace.aestronglyMeasurable g) hc).1 helux
        refine (le_of_eq ?_).trans h1
        refine lintegral_congr fun t ↦ ?_
        have hnn : ‖(c : ℝ)⁻¹ * g t‖₊ = ‖g t‖₊ / c := by
          ext; simp [Real.norm_eq_abs, div_eq_inv_mul]
        rw [hnn]
      have hg_int := hint (fun t ↦ (c : ℝ)⁻¹ * g t)
        ((OrliczSpace.aestronglyMeasurable g).const_mul _) hmod
      refine (hg_int.const_mul (c : ℝ)).congr (Eventually.of_forall fun t ↦ ?_)
      simp only
      calc (c : ℝ) * (x t * ((c : ℝ)⁻¹ * g t))
          = ((c : ℝ) * (c : ℝ)⁻¹) * (g t * x t) := by ring
        _ = g t * x t := by rw [mul_inv_cancel₀ (NNReal.coe_pos.2 hc).ne', one_mul]
  have hmem_cc := landau_memOrlicz_of_forall_integrable (Φ := nComplement Φ) hx_meas hint_sp
  rwa [hΦ.out.nComplement_nComplement] at hmem_cc

end LandauPartIV

section AsymptoticDelta2AndOrliczClass

/-- The Orlicz class `L_Φ(μ) = { f : AEStronglyMeasurable f μ ∧ orliczModular Φ f μ < ∞ }`. -/
@[expose] def InPaperOrliczClass {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧ orliczModular Φ f μ < ∞

/-- Definitional equivalence for `InPaperOrliczClass`. -/
@[simp, grind =] theorem inPaperOrliczClass_iff {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    InPaperOrliczClass Φ f μ ↔ AEStronglyMeasurable f μ ∧ orliczModular Φ f μ < ∞ := Iff.rfl

private lemma orliczModular_two_smul_lt_top_of_asymptotic_delta2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {C U : ℝ} (hC : 0 < C) (hU : 0 ≤ U) (hΔ : ∀ t : ℝ, U ≤ t → Φ (2 * t) ≤ C * Φ t)
    {g : α → ℝ} (hg : orliczModular (toYoungFunction Φ) g μ < ∞) :
    orliczModular (toYoungFunction Φ) (fun t ↦ 2 * g t) μ < ∞ := by
  rw [orliczModular_def] at hg ⊢
  have hpt : ∀ t, toYoungFunction Φ ‖2 * g t‖₊ ≤
      ENNReal.ofReal C * toYoungFunction Φ ‖g t‖₊ + ENNReal.ofReal (Φ (2 * U)) := fun t ↦ by
    simp only [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs, abs_mul,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    by_cases hgt : U ≤ |g t|
    · refine (ENNReal.ofReal_le_ofReal (hΔ |g t| hgt)).trans ?_
      rw [hΦ.abs (g t), ENNReal.ofReal_mul hC.le]
      exact le_self_add
    · have hle : 2 * |g t| ≤ 2 * U := by linarith [not_le.1 hgt]
      refine (ENNReal.ofReal_le_ofReal (hΦ.strictMonoOn_Ici.monotoneOn
        (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity)) hle)).trans ?_
      exact le_add_self
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ)⟩

/-- On any finite measure space `(α, μ)`, if `Φ(2u) ≤ C Φ(u)` for all `u ≥ U`, then
`InPaperOrliczClass (toYoungFunction Φ) f μ` coincides with `MemOrlicz (toYoungFunction Φ) f μ`. -/
theorem orliczClass_eq_orliczSpace_of_asymptotic_delta2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hΔ : ∃ C > 0, ∃ U ≥ 0, ∀ t : ℝ, U ≤ t → Φ (2 * t) ≤ C * Φ t) (f : α → ℝ) :
    InPaperOrliczClass (toYoungFunction Φ) f μ ↔ MemOrlicz (toYoungFunction Φ) f μ := by
  refine ⟨fun ⟨hf, hmod⟩ ↦
      memOrlicz_iff.2 ⟨hf, eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.isYoungFunction hmod⟩,
    fun hmem ↦ ?_⟩
  rw [← inPaperOrliczSpace_iff_memOrlicz hΦ.isYoungFunction, inPaperOrliczSpace_iff] at hmem
  rcases hmem with ⟨hf_meas, θ, hθ_pos, hθ_mod⟩
  rcases hΔ with ⟨C, hC, U, hU, hΔ2⟩
  have hθ_coe_pos : (0 : ℝ) < (θ : ℝ) := NNReal.coe_pos.2 hθ_pos
  have hpow_lt : ∀ k : ℕ,
      orliczModular (toYoungFunction Φ) (fun t ↦ (2 : ℝ) ^ k * (θ : ℝ)⁻¹ * f t) μ < ∞ := by
    intro k
    induction k with
    | zero =>
      rw [orliczModular_def]
      refine lt_of_le_of_lt (le_of_eq ?_) hθ_mod
      refine lintegral_congr fun t ↦ ?_
      have hnn : ‖(2 : ℝ) ^ 0 * (θ : ℝ)⁻¹ * f t‖₊ = ‖f t‖₊ / θ := by
        ext
        simp [Real.norm_eq_abs, div_eq_inv_mul]
      rw [hnn]
    | succ k ih =>
      have hstep := orliczModular_two_smul_lt_top_of_asymptotic_delta2 hΦ hC hU hΔ2 ih
      have heq : (fun t ↦ 2 * ((2 : ℝ) ^ k * (θ : ℝ)⁻¹ * f t)) =
          fun t ↦ (2 : ℝ) ^ (k + 1) * (θ : ℝ)⁻¹ * f t := by
        ext t; ring
      rwa [heq] at hstep
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (θ : ℝ) (one_lt_two : (1 : ℝ) < 2)
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k * (θ : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hθ_coe_pos]
    exact hk.le
  have hmod_f : orliczModular (toYoungFunction Φ) f μ < ∞ := by
    refine lt_of_le_of_lt ?_ (hpow_lt k)
    rw [orliczModular_def, orliczModular_def]
    refine lintegral_mono fun t ↦ hΦ.isYoungFunction.monotone ?_
    rw [← NNReal.coe_le_coe]
    simp only [coe_nnNorm, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (pow_nonneg zero_le_two k) (inv_nonneg.2 θ.coe_nonneg))]
    exact le_mul_of_one_le_left (abs_nonneg _) hge1
  exact ⟨hf_meas, hmod_f⟩

end AsymptoticDelta2AndOrliczClass

end Papers.arxiv_2610_38455
