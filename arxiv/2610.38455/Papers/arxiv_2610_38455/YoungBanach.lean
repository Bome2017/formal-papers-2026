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

public import PaperLib.Analysis.OrliczSobolev.BanachSpace
public import PaperLib.Analysis.Interpolation.OrliczCalderon
public import PaperLib.Probability.MarkovProcess.SuperPoincare

import PaperLib.Analysis.Interpolation.OrliczStein
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Young Functions, Orlicz Spaces, Luxemburg & Orlicz Norms, and Generalized Hölder

Formalization of Section 1 of M. Vali Siadat & W. Urbina-Romero,
*Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`, `OrliczSpacesVali.tex`),
stated on canonical `PaperLib` carriers (`MeasureTheory.IsYoungFunction`,
`MeasureTheory.IsNFunction`, `MeasureTheory.OrliczSpace`, `MeasureTheory.orliczDualNorm`).

## Main declarations

* `Papers.arxiv_2610_38455.IsPaperYoungFunction`,
  `Papers.arxiv_2610_38455.IsPaperYoungFunction.monotoneOn_div_id`,
  `Papers.arxiv_2610_38455.IsPaperYoungFunction.toIsYoungFunction`,
  `Papers.arxiv_2610_38455.isPaperYoungFunction_toYoungFunction`,
  `Papers.arxiv_2610_38455.zygmundYoung`,
  `Papers.arxiv_2610_38455.isYoungFunction_zygmundYoung`.
* `Papers.arxiv_2610_38455.InPaperOrliczSpace`,
  `Papers.arxiv_2610_38455.paperLuxemburgNorm`,
  `Papers.arxiv_2610_38455.orliczSpace_luxemburg_norm_axioms`,
  `Papers.arxiv_2610_38455.memOrlicz_cauchy_complete`,
  `Papers.arxiv_2610_38455.orliczSpace_complete`.
* `Papers.arxiv_2610_38455.youngComplement_isYoungFunction`,
  `Papers.arxiv_2610_38455.nComplement_isPaperYoungFunction`,
  `Papers.arxiv_2610_38455.youngComplement_pos_iff`,
  `Papers.arxiv_2610_38455.powerYoung_one_youngComplement_counterexample`.
* `Papers.arxiv_2610_38455.generalized_holder_inequality`,
  `Papers.arxiv_2610_38455.generalized_holder_orliczSpace`,
  `Papers.arxiv_2610_38455.eLuxemburgNorm_powerYoung_div`,
  `Papers.arxiv_2610_38455.two_mul_rpow_neg_inv_four_gt_one`.
* `Papers.arxiv_2610_38455.paperOrliczNorm`,
  `Papers.arxiv_2610_38455.paperOrliczNorm_axioms`,
  `Papers.arxiv_2610_38455.luxemburgNorm_le_paperOrliczNorm_le_two_mul`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Section 1, lines 31–346):
* Definition 1 & Footnote 1 (`OrliczSpacesVali.tex:39-49`): `IsPaperYoungFunction`,
  `IsPaperYoungFunction.monotoneOn_div_id`, `IsPaperYoungFunction.toIsYoungFunction`,
  `isPaperYoungFunction_toYoungFunction`, `zygmundYoung`, `isYoungFunction_zygmundYoung`.
* Definitions 2–3 (`OrliczSpacesVali.tex:51-76`): `InPaperOrliczSpace`,
  `inPaperOrliczSpace_iff_memOrlicz`, `paperLuxemburgNorm`,
  `paperLuxemburgNorm_eq_toReal_eLuxemburgNorm`,
  `paperLuxemburgNorm_toYoungFunction_eq_luxemburgNorm`, `memOrlicz_powerYoung_volume_iff`.
* Theorem 1 (`OrliczSpacesVali.tex:78-135`): `orliczSpace_luxemburg_norm_axioms`,
  `memOrlicz_cauchy_complete`, `orliczSpace_complete`.
* Definition 4 & Theorem 2 (`OrliczSpacesVali.tex:137-200`): `young_inequality`,
  `youngComplement_isYoungFunction`, `nComplement_isPaperYoungFunction`,
  `youngComplement_pos_iff`, `powerYoung_one_youngComplement_counterexample`.
* Theorem 3 (`OrliczSpacesVali.tex:202-278`): `generalized_holder_inequality`,
  `generalized_holder_orliczSpace`, `eLuxemburgNorm_powerYoung_div`,
  `two_mul_rpow_neg_inv_four_gt_one`.
* Definition 5, Proposition 1, and Theorem 4 (`OrliczSpacesVali.tex:280-335`):
  `paperOrliczNorm`, `paperOrliczNorm_axioms`, `luxemburgNorm_le_paperOrliczNorm_le_two_mul`.

## Formalization Notes

* Definition 1 & Zygmund example (`OrliczSpacesVali.tex:39-49, 75-76`): `zygmundYoung t = t log⁺ t`
  vanishes on `(0, 1]`, so it satisfies the canonical `MeasureTheory.IsYoungFunction` axioms rather
  than strict positivity `Φ(t) > 0` for all `t > 0`.
* Theorem 2 (`OrliczSpacesVali.tex:147-154`): Under Definition 1 (`Φ(0) = 0`, `Φ(t) > 0` for
  `t > 0`, convex, `Φ(t) → ∞`), `Φ(t) = t` (`powerYoung 1`) is a Young function whose complement
  `Ψ = barrierYoung` vanishes at `s = 1`, violating `Ψ(s) > 0` for all `s > 0`. Formalized in
  `powerYoung_one_youngComplement_counterexample` and repaired via `MeasureTheory.IsYoungFunction`
  and `MeasureTheory.IsNFunction` (`youngComplement_pos_iff`).
* Remark following Theorem 3 (`OrliczSpacesVali.tex:277-278`): States that for `Φ(t) = t^p / p`
  and `Ψ(s) = s^{p'} / p'`, the generalized Hölder inequality with Luxemburg norms reduces to
  classical Hölder's inequality with constant `1`; however `‖f‖_{L^{t^p/p}} = p^{-1/p} ‖f‖_p`,
  so `2 ‖f‖_{L^Φ} ‖g‖_{L^Ψ} = (2 p^{-1/p} (p')^{-1/p'}) ‖f‖_p ‖g‖_{p'}`, exceeding `1` at
  `p = 4` (`two_mul_rpow_neg_inv_four_gt_one`).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_38455

section YoungFunctions

/-- A function `Φ : ℝ≥0 → ℝ≥0∞` satisfies `IsPaperYoungFunction` if `Φ 0 = 0`, `Φ t > 0` for all
`t > 0`, `Φ` is convex on `ℝ≥0`, and `Φ t → ∞` as `t → ∞`. -/
@[expose] def IsPaperYoungFunction (Φ : ℝ≥0 → ℝ≥0∞) : Prop :=
  Φ 0 = 0 ∧ (∀ t : ℝ≥0, 0 < t → 0 < Φ t) ∧
    (∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      Φ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * Φ a + (t₂ : ℝ≥0∞) * Φ b) ∧
    Tendsto Φ atTop (𝓝 ∞)

/-- Definitional equivalence for `IsPaperYoungFunction`. -/
@[simp, grind =] theorem isPaperYoungFunction_iff {Φ : ℝ≥0 → ℝ≥0∞} :
    IsPaperYoungFunction Φ ↔
      Φ 0 = 0 ∧ (∀ t : ℝ≥0, 0 < t → 0 < Φ t) ∧
        (∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
          Φ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * Φ a + (t₂ : ℝ≥0∞) * Φ b) ∧
        Tendsto Φ atTop (𝓝 ∞) := Iff.rfl

/-- For any `IsPaperYoungFunction Φ`, the secant quotient `t ↦ Φ t / t` is monotone nondecreasing
on `(0, ∞)`. -/
theorem IsPaperYoungFunction.monotoneOn_div_id {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsPaperYoungFunction Φ) :
    MonotoneOn (fun t : ℝ≥0 ↦ Φ t / (t : ℝ≥0∞)) (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (mem_Ioi.1 hs).ne'
  have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (mem_Ioi.1 ht).ne'
  let θ : ℝ≥0 := s / t
  have hθ_le : θ ≤ 1 := (div_le_one (mem_Ioi.1 ht)).2 hst
  have hθ_sum : θ + (1 - θ) = 1 := add_tsub_cancel_of_le hθ_le
  have hconv := hΦ.2.2.1 t 0 θ (1 - θ) hθ_sum
  rw [hΦ.1, mul_zero, mul_zero, add_zero, add_zero, div_mul_cancel₀ _ (mem_Ioi.1 ht).ne'] at hconv
  have hle : Φ s / (s : ℝ≥0∞) ≤ ((θ : ℝ≥0∞) * Φ t) / (s : ℝ≥0∞) :=
    ENNReal.div_le_div_right hconv (s : ℝ≥0∞)
  refine hle.trans_eq ?_
  have hθ_coe : (θ : ℝ≥0∞) = (s : ℝ≥0∞) / (t : ℝ≥0∞) := ENNReal.coe_div (mem_Ioi.1 ht).ne'
  dsimp only
  rw [hθ_coe, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc (s : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞) * Φ t)
      = ((s : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞)) * ((t : ℝ≥0∞)⁻¹ * Φ t) := by ring
    _ = (t : ℝ≥0∞)⁻¹ * Φ t := by rw [ENNReal.inv_mul_cancel hs0 ENNReal.coe_ne_top, one_mul]

/-- A left-continuous `IsPaperYoungFunction` finite at some positive point is a canonical
`MeasureTheory.IsYoungFunction`. -/
theorem IsPaperYoungFunction.toIsYoungFunction {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsPaperYoungFunction Φ)
    (hcont : ∀ x : ℝ≥0, ContinuousWithinAt Φ (Iic x) x)
    (hfin : ∃ x₁ : ℝ≥0, 0 < x₁ ∧ Φ x₁ < ∞) :
    IsYoungFunction Φ :=
  isYoungFunction_iff.2 ⟨hΦ.1, hΦ.2.2.1, hcont, ⟨hfin, ⟨1, hΦ.2.1 1 zero_lt_one⟩⟩⟩

/-- Every real $N$-function induces an `IsPaperYoungFunction` via `toYoungFunction`. -/
theorem isPaperYoungFunction_toYoungFunction {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    IsPaperYoungFunction (toYoungFunction Φ) :=
  ⟨hΦ.isYoungFunction.map_zero,
    fun t ht ↦ by
      rw [toYoungFunction_apply, ENNReal.ofReal_pos]
      exact hΦ.pos_of_ne_zero (NNReal.coe_pos.2 ht).ne',
    fun a b t₁ t₂ ht ↦ hΦ.isYoungFunction.convex_le ht,
    hΦ.isYoungFunction.tendsto_atTop⟩

/-- For every `p ≥ 1`, `powerYoung p t = t ^ p` satisfies `IsPaperYoungFunction`. -/
theorem isPaperYoungFunction_powerYoung {p : ℝ} (hp : 1 ≤ p) :
    IsPaperYoungFunction (powerYoung p) :=
  ⟨(isYoungFunction_powerYoung hp).map_zero,
    fun t ht ↦ by
      rw [powerYoung_apply]
      exact ENNReal.rpow_pos (ENNReal.coe_pos.2 ht) ENNReal.coe_ne_top,
    fun a b t₁ t₂ ht ↦ (isYoungFunction_powerYoung hp).convex_le ht,
    (isYoungFunction_powerYoung hp).tendsto_atTop⟩

/-- The Zygmund Young function `Φ(t) = t * log⁺ t`. -/
@[expose] def zygmundYoung (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((t : ℝ) * Real.log (max (t : ℝ) 1))

/-- Definitional unfolding of `zygmundYoung`. -/
theorem zygmundYoung_def :
    zygmundYoung = fun t : ℝ≥0 ↦ ENNReal.ofReal ((t : ℝ) * Real.log (max (t : ℝ) 1)) := rfl

/-- Pointwise evaluation of `zygmundYoung`. -/
@[simp, grind =] theorem zygmundYoung_apply (t : ℝ≥0) :
    zygmundYoung t = ENNReal.ofReal ((t : ℝ) * Real.log (max (t : ℝ) 1)) := rfl

private lemma mul_log_max_one_eq_max_zero {x : ℝ} (hx : 0 ≤ x) :
    x * Real.log (max x 1) = max 0 (x * Real.log x) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [max_eq_right hx1, Real.log_one, mul_zero, eq_comm, max_eq_left_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx hx1)
  · rw [max_eq_left hx1.le, eq_comm, max_eq_right_iff]
    exact mul_nonneg hx (Real.log_nonneg hx1.le)

private lemma convexOn_real_zygmund :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x * Real.log (max x 1)) := by
  have hsup : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ max 0 (x * Real.log x)) :=
    (convexOn_const 0 (convex_Ici 0)).sup Real.convexOn_mul_log
  exact hsup.congr fun x hx ↦ (mul_log_max_one_eq_max_zero hx).symm

/-- The Zygmund function `t ↦ t * log⁺ t` is a canonical `MeasureTheory.IsYoungFunction`. -/
theorem isYoungFunction_zygmundYoung : IsYoungFunction zygmundYoung := by
  refine isYoungFunction_iff.2 ⟨by simp [zygmundYoung_apply], ?_, ?_, ⟨?_, ?_⟩⟩
  · intro a b t₁ t₂ ht
    have hnn : ∀ x : ℝ≥0, 0 ≤ (x : ℝ) * Real.log (max (x : ℝ) 1) := fun x ↦
      mul_nonneg x.coe_nonneg (Real.log_nonneg (le_max_right _ _))
    have hc := convexOn_real_zygmund.2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
      t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
    simp only [smul_eq_mul, zygmundYoung_apply, NNReal.coe_add, NNReal.coe_mul] at hc ⊢
    refine (ENNReal.ofReal_le_ofReal hc).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (hnn a)) (mul_nonneg t₂.coe_nonneg (hnn b)),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  · intro x
    refine (ENNReal.continuous_ofReal.comp (continuousOn_univ.1 ?_)).continuousWithinAt
    exact NNReal.continuous_coe.continuousOn.mul
      (Real.continuousOn_log.comp (NNReal.continuous_coe.max continuous_const).continuousOn
        fun t _ ↦ (zero_lt_one.trans_le (le_max_right _ _)).ne')
  · exact ⟨1, zero_lt_one, by simp [zygmundYoung_apply]⟩
  · refine ⟨2, ?_⟩
    rw [zygmundYoung_apply, ENNReal.ofReal_pos]
    rw [max_eq_left (by norm_num : (1 : ℝ) ≤ (2 : ℝ≥0))]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end YoungFunctions

section OrliczSpaceAndLuxemburgNorm

variable {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]

/-- A strongly measurable function `f : α → E` satisfies `InPaperOrliczSpace Φ f μ` if
`∫⁻ x, Φ(‖f x‖₊ / c) ∂μ < ∞` for some `c > 0`. -/
@[expose] def InPaperOrliczSpace (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧ ∃ c : ℝ≥0, 0 < c ∧ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ < ∞

/-- Definitional equivalence for `InPaperOrliczSpace`. -/
@[simp, grind =] theorem inPaperOrliczSpace_iff {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E} {μ : Measure α} :
    InPaperOrliczSpace Φ f μ ↔
      AEStronglyMeasurable f μ ∧ ∃ c : ℝ≥0, 0 < c ∧ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ < ∞ := Iff.rfl

/-- Equivalence between `InPaperOrliczSpace` and canonical `MeasureTheory.MemOrlicz` (valid
without `Δ₂`). -/
theorem inPaperOrliczSpace_iff_memOrlicz {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} :
    InPaperOrliczSpace Φ f μ ↔ MemOrlicz Φ f μ := by
  rw [inPaperOrliczSpace_iff, memOrlicz_iff]
  refine and_congr_right fun hf ↦ ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨c, hc, hmod⟩
    lift ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ to ℝ≥0 using hmod.ne with M hM
    set k : ℝ≥0 := max 1 M
    have hk1 : 1 ≤ k := le_max_left 1 M
    have hk0 : 0 < k := zero_lt_one.trans_le hk1
    have hc' : 0 < c * k := mul_pos hc hk0
    have hint : ∫⁻ x, Φ (‖f x‖₊ / (c * k)) ∂μ ≤ 1 := by
      have hmono : ∀ x, Φ (‖f x‖₊ / (c * k)) ≤ ((k⁻¹ : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / c) :=
        fun x ↦ by
          rw [← div_div, div_eq_inv_mul (‖f x‖₊ / c) k]
          exact hΦ.map_mul_le (inv_le_one_of_one_le₀ hk1) (‖f x‖₊ / c)
      refine (lintegral_mono hmono).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← hM, ← ENNReal.coe_mul]
      exact ENNReal.coe_le_one_iff.2
        ((inv_mul_le_iff₀ hk0).2 ((le_max_right 1 M).trans_eq (mul_one k).symm))
    exact ((eLuxemburgNorm_le_coe_iff hΦ hf hc').2 hint).trans_lt ENNReal.coe_lt_top
  · lift eLuxemburgNorm Φ f μ to ℝ≥0 using hlt.ne with r hr
    refine ⟨r + 1, by positivity, ?_⟩
    exact ((eLuxemburgNorm_le_coe_iff hΦ hf (by positivity)).1
      (hr.symm.le.trans (ENNReal.coe_le_coe.2 le_self_add))).trans_lt ENNReal.one_lt_top

/-- The Luxemburg norm of `f` with respect to `Φ`, defined by
`inf { c > 0 : ∫⁻ x, Φ(‖f x‖₊ / c) ∂μ ≤ 1 }`. -/
@[expose] def paperLuxemburgNorm (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : ℝ :=
  (⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1), (c : ℝ≥0∞)).toReal

/-- Definitional unfolding of `paperLuxemburgNorm`. -/
theorem paperLuxemburgNorm_def (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    paperLuxemburgNorm Φ f μ =
      (⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1), (c : ℝ≥0∞)).toReal := rfl

/-- Bridge from `paperLuxemburgNorm` to `(eLuxemburgNorm Φ f μ).toReal`. -/
theorem paperLuxemburgNorm_eq_toReal_eLuxemburgNorm (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    paperLuxemburgNorm Φ f μ = (eLuxemburgNorm Φ f μ).toReal := by
  rw [paperLuxemburgNorm_def, eLuxemburgNorm_def]

/-- Exact equality between `paperLuxemburgNorm (toYoungFunction Φ)` and
`MeasureTheory.luxemburgNorm Φ`. -/
theorem paperLuxemburgNorm_toYoungFunction_eq_luxemburgNorm (Φ : ℝ → ℝ) (f : α → E)
    (μ : Measure α) :
    paperLuxemburgNorm (toYoungFunction Φ) f μ = MeasureTheory.luxemburgNorm Φ f μ := by
  rw [paperLuxemburgNorm_eq_toReal_eLuxemburgNorm, MeasureTheory.luxemburgNorm_def]

/-- For `Φ(t) = t ^ p` (`1 ≤ p`), `MemOrlicz (powerYoung p)` on `(Fin d → ℝ, volume)` coincides
with `MemLp`. -/
theorem memOrlicz_powerYoung_volume_iff {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : (Fin d → ℝ) → E} :
    MemOrlicz (powerYoung p) f volume ↔ MemLp f (ENNReal.ofReal p) volume :=
  memOrlicz_powerYoung_iff hp

/-- Exact norm coincidence `eLuxemburgNorm (powerYoung p) f volume = eLpNorm f p volume`
on `ℝ^d` (`1 ≤ p`). -/
theorem eLuxemburgNorm_powerYoung_volume {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : (Fin d → ℝ) → E} (hf : AEStronglyMeasurable f volume) :
    eLuxemburgNorm (powerYoung p) f volume = eLpNorm f (ENNReal.ofReal p) volume :=
  eLuxemburgNorm_powerYoung hp hf

/-- For any `IsYoungFunction Φ`, the Luxemburg norm on `MemOrlicz Φ · μ` satisfies definiteness
(`‖f‖ = 0 ↔ f =ᵐ[μ] 0`), scalar homogeneity, and the triangle inequality. -/
theorem orliczSpace_luxemburg_norm_axioms {𝕜 F : Type*} [NormedField 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f g : α → F} {μ : Measure α}
    (hf : MemOrlicz Φ f μ) (hg : MemOrlicz Φ g μ) (c : 𝕜) :
    (paperLuxemburgNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0) ∧
      paperLuxemburgNorm Φ (c • f) μ = ‖c‖ * paperLuxemburgNorm Φ f μ ∧
      paperLuxemburgNorm Φ (f + g) μ ≤
        paperLuxemburgNorm Φ f μ + paperLuxemburgNorm Φ g μ := by
  simp only [paperLuxemburgNorm_eq_toReal_eLuxemburgNorm]
  refine ⟨?_, ?_, ?_⟩
  · rw [ENNReal.toReal_eq_zero_iff, or_iff_left hf.eLuxemburgNorm_lt_top.ne,
      eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ hf.aestronglyMeasurable]
  · rw [eLuxemburgNorm_const_smul hΦ, ENNReal.toReal_mul, toReal_eNorm]
  · rw [← ENNReal.toReal_add hf.eLuxemburgNorm_lt_top.ne hg.eLuxemburgNorm_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨hf.eLuxemburgNorm_lt_top.ne, hg.eLuxemburgNorm_lt_top.ne⟩)
      (eLuxemburgNorm_add_le hΦ hf.aestronglyMeasurable hg.aestronglyMeasurable)

private lemma youngFunction_sum_div_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    ∀ {N : ℕ} {a r : ℕ → ℝ≥0} {R : ℝ≥0},
      (∀ k, 0 < r k) → 0 < R → ∑ k ∈ Finset.range N, r k ≤ R →
      Φ ((∑ k ∈ Finset.range N, a k) / R) ≤
        ∑ k ∈ Finset.range N, ((r k / R : ℝ≥0) : ℝ≥0∞) * Φ (a k / r k)
  | 0, _, _, _, _, _, _ => by simp [hΦ.map_zero]
  | N + 1, a, r, R, hr, hR, hsum => by
      set S := ∑ k ∈ Finset.range N, r k
      have hSr : S + r N ≤ R := by simpa [Finset.sum_range_succ, S] using hsum
      rcases eq_or_lt_of_le (zero_le : 0 ≤ S) with hS0 | hS_pos
      · have hS_eq : S = 0 := hS0.symm
        have ha_zero : ∑ k ∈ Finset.range N, a k = 0 := by
          rcases eq_or_ne N 0 with rfl | hN0
          · simp
          · exfalso
            have h0 : r 0 ≤ S :=
              Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.pos_of_ne_zero hN0))
            exact not_le_of_gt (hr 0) (h0.trans_eq hS_eq)
        have hθ : r N / R ≤ 1 := (div_le_one hR).2 (by simpa [hS_eq] using hSr)
        have harg : (∑ k ∈ Finset.range (N + 1), a k) / R = (r N / R) * (a N / r N) := by
          rw [Finset.sum_range_succ, ha_zero, zero_add]
          ext; push_cast; field_simp [(NNReal.coe_pos.2 (hr N)).ne', (NNReal.coe_pos.2 hR).ne']
        rw [harg, Finset.sum_range_succ]
        exact (hΦ.map_mul_le hθ _).trans le_add_self
      · set M := S + r N
        have hM_pos : 0 < M := add_pos hS_pos (hr N)
        have hM_le : M ≤ R := hSr
        have hw : S / M + r N / M = 1 := by
          ext; simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, ← add_div]
          exact div_self (NNReal.coe_pos.2 hM_pos).ne'
        have hargM : (∑ k ∈ Finset.range (N + 1), a k) / M =
            (S / M) * ((∑ k ∈ Finset.range N, a k) / S) + (r N / M) * (a N / r N) := by
          rw [Finset.sum_range_succ]
          ext; push_cast
          field_simp [(NNReal.coe_pos.2 hS_pos).ne', (NNReal.coe_pos.2 (hr N)).ne',
            (NNReal.coe_pos.2 hM_pos).ne']
        have hargR : (∑ k ∈ Finset.range (N + 1), a k) / R =
            (M / R) * ((∑ k ∈ Finset.range (N + 1), a k) / M) := by
          ext; push_cast; field_simp [(NNReal.coe_pos.2 hM_pos).ne', (NNReal.coe_pos.2 hR).ne']
        have hih := youngFunction_sum_div_le hΦ (a := a) hr hS_pos (le_rfl : S ≤ S)
        calc Φ ((∑ k ∈ Finset.range (N + 1), a k) / R)
            ≤ ((M / R : ℝ≥0) : ℝ≥0∞) * Φ ((∑ k ∈ Finset.range (N + 1), a k) / M) := by
              rw [hargR]; exact hΦ.map_mul_le ((div_le_one hR).2 hM_le) _
          _ ≤ ((M / R : ℝ≥0) : ℝ≥0∞) *
                (((S / M : ℝ≥0) : ℝ≥0∞) * Φ ((∑ k ∈ Finset.range N, a k) / S) +
                  ((r N / M : ℝ≥0) : ℝ≥0∞) * Φ (a N / r N)) := by
              rw [hargM]; exact mul_le_mul_of_nonneg_left (hΦ.convex_le hw) zero_le
          _ ≤ ((M / R : ℝ≥0) : ℝ≥0∞) *
                (((S / M : ℝ≥0) : ℝ≥0∞) *
                  (∑ k ∈ Finset.range N, ((r k / S : ℝ≥0) : ℝ≥0∞) * Φ (a k / r k)) +
                  ((r N / M : ℝ≥0) : ℝ≥0∞) * Φ (a N / r N)) := by
              gcongr
          _ = ∑ k ∈ Finset.range (N + 1), ((r k / R : ℝ≥0) : ℝ≥0∞) * Φ (a k / r k) := by
              rw [Finset.sum_range_succ, mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [← mul_assoc]
                congr 1
                rw [← ENNReal.coe_mul, ← ENNReal.coe_mul]
                congr 1
                ext; push_cast
                field_simp [(NNReal.coe_pos.2 hS_pos).ne', (NNReal.coe_pos.2 hM_pos).ne',
                  (NNReal.coe_pos.2 hR).ne']
              · congr 1
                rw [← ENNReal.coe_mul]
                congr 1
                ext; push_cast
                field_simp [(NNReal.coe_pos.2 hM_pos).ne', (NNReal.coe_pos.2 hR).ne']

/-- Riesz–Fischer Cauchy completeness of `MemOrlicz Φ · μ` under `paperLuxemburgNorm Φ` for any
canonical `MeasureTheory.IsYoungFunction Φ` and complete normed group `F`. -/
theorem memOrlicz_cauchy_complete {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {μ : Measure α} {f : ℕ → α → F}
    (hf : ∀ n, MemOrlicz Φ (f n) μ)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      paperLuxemburgNorm Φ (f m - f n) μ < ε) :
    ∃ g : α → F, MemOrlicz Φ g μ ∧
      Tendsto (fun n ↦ paperLuxemburgNorm Φ (f n - g) μ) atTop (𝓝 0) := by
  have hex_idx : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      paperLuxemburgNorm Φ (f m - f n) μ < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ↦ hcauchy ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  choose idx hidx using hex_idx
  let sub : ℕ → ℕ := Nat.rec (idx 0) fun k prev ↦ max (prev + 1) (idx (k + 1))
  have hsub_strict : StrictMono sub := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hsub_ge : ∀ k, idx k ≤ sub k := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let r : ℕ → ℝ≥0 := fun k ↦ (1 / 2 : ℝ≥0) ^ (k + 1)
  have hr_pos : ∀ k, 0 < r k := fun _ ↦ by positivity
  let fn : ℕ → α → F := fun k x ↦
    (hf (sub k)).aestronglyMeasurable.mk (f (sub k)) x
  have hfn_sm : ∀ k, StronglyMeasurable (fn k) := fun k ↦
    (hf (sub k)).aestronglyMeasurable.stronglyMeasurable_mk
  have hfn_ae : ∀ k, f (sub k) =ᵐ[μ] fn k := fun k ↦
    (hf (sub k)).aestronglyMeasurable.ae_eq_mk
  let u : ℕ → α → F := fun k x ↦ fn (k + 1) x - fn k x
  have hu_sm : ∀ k, StronglyMeasurable (u k) := fun k ↦ (hfn_sm (k + 1)).sub (hfn_sm k)
  have hu_mod : ∀ k, ∫⁻ x, Φ (‖u k x‖₊ / r k) ∂μ ≤ 1 := fun k ↦ by
    refine (eLuxemburgNorm_le_coe_iff hΦ (hu_sm k).aestronglyMeasurable (hr_pos k)).1 ?_
    have hae : u k =ᵐ[μ] f (sub (k + 1)) - f (sub k) :=
      ((hfn_ae (k + 1)).sub (hfn_ae k)).symm
    have hlt := hidx k (sub (k + 1))
      ((hsub_ge k).trans (hsub_strict (Nat.lt_succ_self k)).le) (sub k) (hsub_ge k)
    rw [paperLuxemburgNorm_eq_toReal_eLuxemburgNorm] at hlt
    have hfin := ((hf (sub (k + 1))).sub hΦ (hf (sub k))).eLuxemburgNorm_lt_top.ne
    rw [eLuxemburgNorm_congr_ae hae, ← ENNReal.ofReal_toReal hfin,
      show (r k : ℝ≥0∞) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) by
        simp [r, ENNReal.ofReal_pow]]
    exact ENNReal.ofReal_le_ofReal hlt.le
  have hsum_r : ∀ m N, ∑ k ∈ Finset.range N, r (m + k) ≤ 2 * r m := fun m N ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    have hgeom : ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity,
        show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
    calc ∑ k ∈ Finset.range N, (r (m + k) : ℝ)
        = (r m : ℝ) * ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [r, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
          rw [show m + k + 1 = (m + 1) + k by omega, pow_add]
      _ ≤ 2 * (r m : ℝ) := by nlinarith [(r m).coe_nonneg]
  have hpart : ∀ m N,
      ∫⁻ x, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m)) ∂μ ≤ 1 := fun m N ↦ by
    let fterm : ℕ → α → ℝ≥0∞ := fun k x ↦
      ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) * Φ (‖u (m + k) x‖₊ / r (m + k))
    have hpt : ∀ x, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m)) ≤
        ∑ k ∈ Finset.range N, fterm k x := fun x ↦
      youngFunction_sum_div_le hΦ (fun k ↦ hr_pos (m + k)) (mul_pos (by norm_num) (hr_pos m))
        (hsum_r m N)
    calc ∫⁻ x, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m)) ∂μ
        ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) *
            ∫⁻ x, Φ (‖u (m + k) x‖₊ / r (m + k)) ∂μ := by
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_finsetSum (f := fterm) _ fun k _ ↦
            (hΦ.measurable.comp ((hu_sm (m + k)).nnNorm.measurable.div_const _)).const_mul _]
          exact Finset.sum_congr rfl fun k _ ↦ lintegral_const_mul' _ _ ENNReal.coe_ne_top
      _ ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) * 1 := by
          gcongr with k _; exact hu_mod (m + k)
      _ ≤ 1 := by
          simp only [mul_one, show ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) =
            ((∑ k ∈ Finset.range N, r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
            ENNReal.coe_le_one_iff, ← Finset.sum_div]
          exact (div_le_one (mul_pos (by norm_num) (hr_pos m))).2 (hsum_r m N)
  have hmeas_part : ∀ m N, Measurable fun x ↦
      Φ ((∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m)) := fun m N ↦
    hΦ.measurable.comp <|
      (Finset.measurable_sum _ fun k _ ↦ (hu_sm (m + k)).nnNorm.measurable).div_const _
  have hsup_le : ∀ m,
      ∫⁻ x, (⨆ N, Φ ((∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m))) ∂μ ≤ 1 := fun m ↦ by
    rw [lintegral_iSup (hmeas_part m) (fun N₁ N₂ hN x ↦ hΦ.monotone
      (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) zero_le))]
    exact iSup_le (hpart m)
  have hae_summable_norm : ∀ᵐ x ∂μ, Summable (fun k ↦ ‖u k x‖) := by
    filter_upwards [ae_lt_top (Measurable.iSup (hmeas_part 0))
      ((hsup_le 0).trans_lt ENNReal.one_lt_top).ne] with x hx
    lift (⨆ N, Φ ((∑ k ∈ Finset.range N, ‖u (0 + k) x‖₊) / (2 * r 0)))
      to ℝ≥0 using hx.ne with B hB
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.tendsto_atTop B)
    refine summable_of_sum_range_le (c := (M * (2 * r 0) : ℝ≥0)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hNle : (∑ k ∈ Finset.range N, ‖u k x‖₊) / (2 * r 0) ≤ M := by
      by_contra hgt; push Not at hgt
      have h2 : Φ ((∑ k ∈ Finset.range N, ‖u k x‖₊) / (2 * r 0)) ≤ (B : ℝ≥0∞) := by
        rw [hB]; simpa only [zero_add] using le_iSup
          (fun N ↦ Φ ((∑ k ∈ Finset.range N, ‖u (0 + k) x‖₊) / (2 * r 0))) N
      exact ((hM _ hgt.le).trans_le h2).false
    simpa only [NNReal.coe_sum, coe_nnNorm] using
      NNReal.coe_le_coe.2 ((div_le_iff₀ (show 0 < 2 * r 0 by positivity)).1 hNle)
  have hae_summable : ∀ᵐ x ∂μ, Summable (fun k ↦ u k x) :=
    hae_summable_norm.mono fun _ h ↦ h.of_norm
  let g : α → F := fun x ↦ fn 0 x + ∑' k, u k x
  have hg_meas : AEStronglyMeasurable g μ :=
    (hfn_sm 0).aestronglyMeasurable.add <| aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hu_sm k).aestronglyMeasurable)
      (hae_summable.mono fun x hx ↦ hx.hasSum.tendsto_sum_nat)
  have htel : ∀ m x, fn m x - fn 0 x = ∑ k ∈ Finset.range m, u k x := fun m x ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← ih]; dsimp [u]; abel
  have htail_le : ∀ m, eLuxemburgNorm Φ (g - f (sub m)) μ ≤ (2 * r m : ℝ≥0) := fun m ↦ by
    have hae_gm : g - f (sub m) =ᵐ[μ] g - fn m :=
      EventuallyEq.rfl.sub (hfn_ae m)
    rw [eLuxemburgNorm_congr_ae hae_gm,
      eLuxemburgNorm_le_coe_iff hΦ (hg_meas.sub (hfn_sm m).aestronglyMeasurable)
        (mul_pos (by norm_num) (hr_pos m))]
    refine (lintegral_mono_ae ?_).trans (hsup_le m)
    filter_upwards [hae_summable, hae_summable_norm] with x hsum hsum_n
    have hdiff : g x - fn m x = ∑' k, u (m + k) x := by
      have h1 : g x - fn m x = (∑' k, u k x) - (fn m x - fn 0 x) := by dsimp [g]; abel
      rw [h1, htel m x, ← hsum.sum_add_tsum_nat_add m, add_sub_cancel_left]
      simp_rw [add_comm _ m]
    have hshift : Summable (fun k ↦ ‖u (m + k) x‖) := by
      simpa only [add_comm m] using (summable_nat_add_iff m).2 hsum_n
    let S : ℝ≥0 := ⟨∑' k, ‖u (m + k) x‖, tsum_nonneg fun _ ↦ norm_nonneg _⟩
    have hnorm_le : ‖(g - fn m) x‖₊ ≤ S := NNReal.coe_le_coe.1 <| by
      change ‖g x - fn m x‖ ≤ ∑' k, ‖u (m + k) x‖
      rw [hdiff]; exact norm_tsum_le_tsum_norm hshift
    have h1 : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m)) atTop
        (𝓝 (S / (2 * r m))) := Tendsto.div_const (by
      rw [← NNReal.tendsto_coe, show (S : ℝ) = ∑' k, ‖u (m + k) x‖ from rfl]
      exact hshift.hasSum.tendsto_sum_nat.congr fun N ↦ by simp [NNReal.coe_sum]) _
    have hmem_Iic : ∀ N,
        (∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m) ∈ Iic (S / (2 * r m)) := fun N ↦ by
      refine div_le_div_of_nonneg_right (NNReal.coe_le_coe.1 ?_) (zero_le : 0 ≤ 2 * r m)
      change (↑(∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) : ℝ) ≤ ∑' k, ‖u (m + k) x‖
      simpa only [NNReal.coe_sum, coe_nnNorm] using
        hshift.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)
    have hnhds : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m)) atTop
        (𝓝[≤] (S / (2 * r m))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 (Eventually.of_forall hmem_Iic)
    have hΦ_tend : Tendsto (fun N ↦ Φ ((∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m))) atTop
        (𝓝 (Φ (S / (2 * r m)))) :=
      (hΦ.continuousWithinAt_Iic (S / (2 * r m))).tendsto.comp hnhds
    exact (hΦ.monotone (div_le_div_of_nonneg_right hnorm_le zero_le)).trans
      (le_of_tendsto' hΦ_tend fun N ↦ le_iSup
        (fun N ↦ Φ ((∑ k ∈ Finset.range N, ‖u (m + k) x‖₊) / (2 * r m))) N)
  have hg_mem : MemOrlicz Φ g μ := by
    have hsub0 : MemOrlicz Φ (g - f (sub 0)) μ :=
      memOrlicz_iff.2 ⟨hg_meas.sub (hf (sub 0)).aestronglyMeasurable,
        (htail_le 0).trans_lt ENNReal.coe_lt_top⟩
    simpa only [sub_add_cancel] using hsub0.add hΦ (hf (sub 0))
  refine ⟨g, hg_mem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hcauchy (ε / 2) (half_pos hε)
  have hpow0 : Tendsto (fun m : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ (m + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, ← mul_assoc] using (tendsto_const_nhds.mul h1).mul_const (1 / 2 : ℝ)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hpow0.eventually (Iio_mem_nhds (half_pos hε)))
  let M : ℕ := max N₀ (sub m₀)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  let k : ℕ := max m₀ N₀
  have hk_m₀ : m₀ ≤ k := le_max_left _ _
  have hsub_k_N₀ : N₀ ≤ sub k := (le_max_right m₀ N₀).trans (hsub_strict.id_le k)
  have h1 : paperLuxemburgNorm Φ (f n - f (sub k)) μ < ε / 2 := hN₀ n hn_N₀ (sub k) hsub_k_N₀
  have h2 : paperLuxemburgNorm Φ (f (sub k) - g) μ < ε / 2 := by
    have hneg : f (sub k) - g = -(g - f (sub k)) := (neg_sub g (f (sub k))).symm
    rw [paperLuxemburgNorm_eq_toReal_eLuxemburgNorm, hneg, eLuxemburgNorm_neg]
    refine lt_of_le_of_lt ?_ (hm₀ k hk_m₀)
    simpa [r] using ENNReal.toReal_mono ENNReal.coe_ne_top (htail_le k)
  have htri : paperLuxemburgNorm Φ (f n - g) μ ≤
      paperLuxemburgNorm Φ (f n - f (sub k)) μ + paperLuxemburgNorm Φ (f (sub k) - g) μ := by
    have heq : f n - g = (f n - f (sub k)) + (f (sub k) - g) := (sub_add_sub_cancel _ _ _).symm
    rw [heq, paperLuxemburgNorm_eq_toReal_eLuxemburgNorm,
      paperLuxemburgNorm_eq_toReal_eLuxemburgNorm,
      paperLuxemburgNorm_eq_toReal_eLuxemburgNorm]
    have hf1 := ((hf n).sub hΦ (hf (sub k))).eLuxemburgNorm_lt_top.ne
    have hf2 := ((hf (sub k)).sub hΦ hg_mem).eLuxemburgNorm_lt_top.ne
    rw [← ENNReal.toReal_add hf1 hf2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf1, hf2⟩)
      (eLuxemburgNorm_add_le hΦ ((hf n).sub hΦ (hf (sub k))).aestronglyMeasurable
        ((hf (sub k)).sub hΦ hg_mem).aestronglyMeasurable)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    rw [paperLuxemburgNorm_eq_toReal_eLuxemburgNorm]; exact ENNReal.toReal_nonneg)]
  linarith

/-- For a complete normed group `F` and any real $N$-function `Φ`, `OrliczSpace F Φ μ` equipped
with the Luxemburg norm is a complete metric space. -/
theorem orliczSpace_complete {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {μ : Measure α} :
    CompleteSpace (OrliczSpace F Φ μ) :=
  OrliczSpace.instCompleteSpace

end OrliczSpaceAndLuxemburgNorm

section ComplementaryFunctionAndHolder

/-- Young's inequality `t * s ≤ Φ(t) + Ψ(s)` where `Ψ = youngComplement Φ`. -/
theorem young_inequality (Φ : ℝ≥0 → ℝ≥0∞) (t s : ℝ≥0) :
    (t : ℝ≥0∞) * (s : ℝ≥0∞) ≤ Φ t + youngComplement Φ s :=
  mul_le_add_youngComplement Φ t s

/-- For any canonical `MeasureTheory.IsYoungFunction Φ`, its Legendre–Fenchel complement
`youngComplement Φ` is again a `MeasureTheory.IsYoungFunction`. -/
theorem youngComplement_isYoungFunction {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    IsYoungFunction (youngComplement Φ) :=
  hΦ.youngComplement

/-- For any real $N$-function `Φ`, the complement `toYoungFunction (nComplement Φ)` satisfies
`IsPaperYoungFunction`. -/
theorem nComplement_isPaperYoungFunction {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    IsPaperYoungFunction (toYoungFunction (nComplement Φ)) :=
  isPaperYoungFunction_toYoungFunction hΦ.nComplement

/-- Strict positivity `∀ s > 0, 0 < youngComplement Φ s` holds if and only if
`∀ ε > 0, ∃ t > 0, Φ t ≤ ε * t`. -/
theorem youngComplement_pos_iff (Φ : ℝ≥0 → ℝ≥0∞) :
    (∀ s : ℝ≥0, 0 < s → 0 < youngComplement Φ s) ↔
      ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ Φ t ≤ (ε : ℝ≥0∞) * (t : ℝ≥0∞) := by
  refine ⟨fun hpos ε hε ↦ ?_, fun hsmall s hs ↦ ?_⟩
  · have hlt : (0 : ℝ≥0∞) < youngComplement Φ (ε / 2) := hpos (ε / 2) (half_pos hε)
    rw [youngComplement_apply, lt_iSup_iff] at hlt
    obtain ⟨t, ht⟩ := hlt
    have ht_pos : 0 < t := by
      by_contra! hle
      rw [nonpos_iff_eq_zero.1 hle] at ht
      simp at ht
    refine ⟨t, ht_pos, ?_⟩
    have hsub : 0 < (t : ℝ≥0∞) * ((ε / 2 : ℝ≥0) : ℝ≥0∞) - Φ t := ht
    have hle1 : Φ t ≤ (t : ℝ≥0∞) * ((ε / 2 : ℝ≥0) : ℝ≥0∞) := le_of_lt (tsub_pos_iff_lt.1 hsub)
    refine hle1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 (NNReal.half_le_self ε)) zero_le
  · obtain ⟨t, ht_pos, hle⟩ := hsmall (s / 2) (half_pos hs)
    have hlt_s : (s / 2 : ℝ≥0) < s := NNReal.half_lt_self hs.ne'
    have hlt_prod : (t : ℝ≥0∞) * ((s / 2 : ℝ≥0) : ℝ≥0∞) < (t : ℝ≥0∞) * (s : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.2 (mul_lt_mul_of_pos_left hlt_s ht_pos)
    have hpos_sub : 0 < (t : ℝ≥0∞) * (s : ℝ≥0∞) - Φ t :=
      tsub_pos_of_lt (hle.trans_lt (by simpa [mul_comm] using hlt_prod))
    rw [youngComplement_apply]
    exact lt_of_lt_of_le hpos_sub (le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * (s : ℝ≥0∞) - Φ u) t)

/-- The linear Young function `powerYoung 1` satisfies `IsPaperYoungFunction`, while its
Legendre–Fenchel complement vanishes at `1`. -/
theorem powerYoung_one_youngComplement_counterexample :
    IsPaperYoungFunction (powerYoung 1) ∧ youngComplement (powerYoung 1) 1 = 0 := by
  refine ⟨isPaperYoungFunction_powerYoung le_rfl, ?_⟩
  rw [youngComplement_powerYoung_one, barrierYoung_apply, ite_eq_left (by norm_num : (1 : ℝ≥0) ≤ 1)]

/-- Generalized Hölder inequality on `MemOrlicz`:
`∫ ‖f x‖ * ‖g x‖ ∂μ ≤ 2 * paperLuxemburgNorm Φ f μ * paperLuxemburgNorm (youngComplement Φ) g μ`. -/
theorem generalized_holder_inequality {α E₁ E₂ : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hf : MemOrlicz Φ f μ) (hg : MemOrlicz (youngComplement Φ) g μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      2 * paperLuxemburgNorm Φ f μ *
        paperLuxemburgNorm (youngComplement Φ) g μ := by
  have hholder := lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm),
    lintegral_congr fun x ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]]
  simpa [paperLuxemburgNorm_eq_toReal_eLuxemburgNorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2))
      hf.eLuxemburgNorm_lt_top.ne) hg.eLuxemburgNorm_lt_top.ne) hholder

/-- Generalized Hölder inequality on `OrliczSpace ℝ Φ μ`:
`∫ x, |f x * g x| ∂μ ≤ 2 * ‖f‖ * ‖g‖`. -/
theorem generalized_holder_orliczSpace {α : Type*} [MeasurableSpace α]
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {μ : Measure α}
    (f : OrliczSpace ℝ Φ μ) (g : OrliczSpace ℝ (nComplement Φ) μ) :
    ∫ x, |f x * g x| ∂μ ≤ 2 * ‖f‖ * ‖g‖ := by
  simpa only [Real.norm_eq_abs, OrliczSpace.norm_def, abs_mul] using
    integral_norm_mul_le_two_mul_luxemburgNorm hΦ.out
      (OrliczSpace.memOrlicz f) (OrliczSpace.memOrlicz g)

/-- Exact extended Luxemburg norm of `t ↦ t^p / p` (`1 < p`):
`eLuxemburgNorm (t^p / p) f μ = p^{-1/p} * eLpNorm f p μ`. -/
theorem eLuxemburgNorm_powerYoung_div {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {p : ℝ} (hp : 1 < p) {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm (fun t : ℝ≥0 ↦ powerYoung p t / ENNReal.ofReal p) f μ =
      ENNReal.ofReal (p ^ (-(1 / p))) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let p_nn : ℝ≥0 := ⟨p, hp0.le⟩
  let a : ℝ≥0 := p_nn ^ (1 / p)
  have ha_pos : 0 < a := NNReal.rpow_pos hp0
  have ha_ne0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha_pos.ne'
  have hap_nn : a ^ p = p_nn := NNReal.coe_inj.1 <| by
    change (p ^ (1 / p)) ^ p = p
    rw [← Real.rpow_mul hp0.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hap : (a : ℝ≥0∞) ^ p = ENNReal.ofReal p := by
    rw [← ENNReal.coe_rpow_of_nonneg _ hp0.le, hap_nn]
    exact ENNReal.ofReal_coe_nnreal.symm
  have hmod_eq : ∀ (c : ℝ≥0) (hc : 0 < c),
      (∫⁻ x, powerYoung p (‖f x‖₊ / c) / ENNReal.ofReal p ∂μ) =
        ∫⁻ x, powerYoung p (‖f x‖₊ / (c * a)) ∂μ := fun c hc ↦
    lintegral_congr fun x ↦ by
      simp only [powerYoung_apply, ← hap]
      rw [← ENNReal.div_rpow_of_nonneg _ _ hp0.le]
      congr 1
      rw [← ENNReal.coe_div ha_pos.ne', div_div]
  have hmul_eq : (a : ℝ≥0∞) * eLuxemburgNorm (fun t : ℝ≥0 ↦ powerYoung p t / ENNReal.ofReal p) f μ =
      eLuxemburgNorm (powerYoung p) f μ := by
    refine le_antisymm ?_ ?_
    · rw [eLuxemburgNorm_def (powerYoung p)]
      refine le_iInf fun d ↦ le_iInf fun hd ↦ le_iInf fun hmod ↦ ?_
      have hcd : 0 < d / a := div_pos hd ha_pos
      have hmod' : ∫⁻ x, powerYoung p (‖f x‖₊ / (d / a)) / ENNReal.ofReal p ∂μ ≤ 1 := by
        rwa [hmod_eq (d / a) hcd, div_mul_cancel₀ _ ha_pos.ne']
      have hi : eLuxemburgNorm (fun t : ℝ≥0 ↦ powerYoung p t / ENNReal.ofReal p) f μ ≤
          ((d / a : ℝ≥0) : ℝ≥0∞) := by
        rw [eLuxemburgNorm_def]
        exact iInf₂_le_of_le (d / a) hcd (iInf_le _ hmod')
      exact (mul_le_mul_of_nonneg_left hi zero_le).trans_eq
        (by rw [← ENNReal.coe_mul, mul_div_cancel₀ _ ha_pos.ne'])
    · have hinv : (a : ℝ≥0∞)⁻¹ * eLuxemburgNorm (powerYoung p) f μ ≤
          eLuxemburgNorm (fun t : ℝ≥0 ↦ powerYoung p t / ENNReal.ofReal p) f μ := by
        rw [eLuxemburgNorm_def (fun t : ℝ≥0 ↦ powerYoung p t / ENNReal.ofReal p)]
        refine le_iInf fun c ↦ le_iInf fun hc ↦ le_iInf fun hmod ↦ ?_
        have hi : eLuxemburgNorm (powerYoung p) f μ ≤ ((c * a : ℝ≥0) : ℝ≥0∞) := by
          rw [eLuxemburgNorm_def]
          exact iInf₂_le_of_le (c * a) (mul_pos hc ha_pos) (iInf_le _ (hmod_eq c hc ▸ hmod))
        exact (mul_le_mul_of_nonneg_left hi zero_le).trans_eq (by
          rw [ENNReal.coe_mul, mul_comm (c : ℝ≥0∞), ← mul_assoc,
            ENNReal.inv_mul_cancel ha_ne0 ENNReal.coe_ne_top, one_mul])
      calc eLuxemburgNorm (powerYoung p) f μ
          = (a : ℝ≥0∞) * ((a : ℝ≥0∞)⁻¹ * eLuxemburgNorm (powerYoung p) f μ) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel ha_ne0 ENNReal.coe_ne_top, one_mul]
        _ ≤ (a : ℝ≥0∞) *
            eLuxemburgNorm (fun t : ℝ≥0 ↦ powerYoung p t / ENNReal.ofReal p) f μ :=
          mul_le_mul_of_nonneg_left hinv zero_le
  have ha_inv : ENNReal.ofReal (p ^ (-(1 / p))) = (a : ℝ≥0∞)⁻¹ := by
    rw [Real.rpow_neg hp0.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hp0 _),
      ← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [← eLuxemburgNorm_powerYoung hp.le hf, ha_inv, ← hmul_eq, ← mul_assoc,
    ENNReal.inv_mul_cancel ha_ne0 ENNReal.coe_ne_top, one_mul]

/-- At conjugate exponents `p = 4` and `q = 4 / 3`, the scaling factor `2 * 4^{-1/4} * (4/3)^{-3/4}`
is strictly greater than `1`. -/
theorem two_mul_rpow_neg_inv_four_gt_one :
    (1 : ℝ) < 2 * (4 : ℝ) ^ (-(1 / 4 : ℝ)) * ((4 / 3 : ℝ)) ^ (-(1 / (4 / 3 : ℝ))) := by
  have hpow4 : ∀ x : ℝ, 0 ≤ x → (x ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = x := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have h1 : (4 : ℝ) ^ (-(1 / 4 : ℝ)) * ((4 / 3 : ℝ)) ^ (-(1 / (4 / 3 : ℝ))) =
      ((27 : ℝ) ^ (1 / 4 : ℝ)) / 4 := by
    have h4 : (4 : ℝ) ^ (-(1 / 4 : ℝ)) = (4⁻¹ : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
    have h43 : ((4 / 3 : ℝ)) ^ (-(1 / (4 / 3 : ℝ))) = ((27 / 64 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [show -(1 / (4 / 3 : ℝ)) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.inv_rpow (by norm_num), inv_div]
      calc ((3 / 4 : ℝ)) ^ (3 / 4 : ℝ)
          = ((3 / 4 : ℝ)) ^ ((3 : ℝ) * (1 / 4 : ℝ)) := by norm_num
        _ = (((3 / 4 : ℝ)) ^ ((3 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [Real.rpow_mul (by norm_num)]; norm_num
        _ = ((27 / 64 : ℝ)) ^ (1 / 4 : ℝ) := by rw [Real.rpow_natCast]; norm_num
    rw [h4, h43, ← Real.mul_rpow (by norm_num) (by norm_num)]
    have hmul : (4⁻¹ : ℝ) * (27 / 64 : ℝ) = (27 : ℝ) * (4⁻¹ : ℝ) ^ (4 : ℕ) := by norm_num
    rw [hmul, Real.mul_rpow (by norm_num) (by positivity), hpow4 _ (by norm_num)]
    norm_num [div_eq_mul_inv]
  have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) by norm_num, hpow4 _ (by norm_num)]
  have hlt : (2 : ℝ) < (27 : ℝ) ^ (1 / 4 : ℝ) :=
    h16 ▸ Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [mul_assoc, h1]
  linarith

end ComplementaryFunctionAndHolder

section OrliczDualNormAndEquivalence

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The variational Orlicz norm `‖f‖_{(L^Φ)} = sup { ∫ |f g| dμ : ∫ Ψ(|g|) dμ ≤ 1 }`, realized via
canonical `MeasureTheory.orliczDualNorm`. -/
@[expose] def paperOrliczNorm (Φ : ℝ → ℝ) (f : α → ℝ) (μ : Measure α) : ℝ :=
  orliczDualNorm (toYoungFunction (nComplement Φ)) f μ

/-- Definitional unfolding of `paperOrliczNorm`. -/
theorem paperOrliczNorm_def (Φ : ℝ → ℝ) (f : α → ℝ) (μ : Measure α) :
    paperOrliczNorm Φ f μ = orliczDualNorm (toYoungFunction (nComplement Φ)) f μ := rfl

private lemma eOrliczDualNorm_le_two_mul_eLuxemburgNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ ≤
      2 * eLuxemburgNorm (toYoungFunction Φ) f μ := by
  rw [eOrliczDualNorm_def]
  refine iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hmod ↦ ?_
  have hg_le1 : eLuxemburgNorm (toYoungFunction (nComplement Φ)) g μ ≤ 1 :=
    (eLuxemburgNorm_le_one_iff hΦ.nComplement.isYoungFunction hg).2 hmod
  calc ∫⁻ x, ‖g x‖ₑ * ‖f x‖ₑ ∂μ
      = ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := lintegral_congr fun _ ↦ mul_comm _ _
    _ ≤ 2 * eLuxemburgNorm (toYoungFunction Φ) f μ *
          eLuxemburgNorm (toYoungFunction (nComplement Φ)) g μ := by
        rw [toYoungFunction_nComplement hΦ]
        exact lintegral_enorm_mul_le_two_mul_eLuxemburgNorm hΦ.isYoungFunction hf hg
    _ ≤ 2 * eLuxemburgNorm (toYoungFunction Φ) f μ := by
        simpa using mul_le_mul_of_nonneg_left hg_le1 zero_le

private lemma eLuxemburgNorm_le_eOrliczDualNorm_sigmaFinite [SigmaFinite μ] {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm (toYoungFunction Φ) f μ ≤
      eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ := by
  have hcomp_eq : eLuxemburgNorm (toYoungFunction Φ) (fun x ↦ (f x : ℂ)) μ =
      eLuxemburgNorm (toYoungFunction Φ) f μ :=
    eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun x ↦ by simp)
  rw [← hcomp_eq]
  refine hΦ.eLuxemburgNorm_le_of_forall_enorm_integral_mul_le
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) fun g _ ↦ ?_
  set eg := eLuxemburgNorm (toYoungFunction (nComplement Φ)) (g : α → ℂ) μ
  rcases eq_or_ne eg 0 with heg0 | heg0
  · have hg0 : (g : α → ℂ) =ᵐ[μ] 0 :=
      (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.nComplement.isYoungFunction
        g.aestronglyMeasurable).1 heg0
    rw [integral_eq_zero_of_ae (hg0.mono fun x hx ↦ by simp [hx]), eNorm_zero]
    exact zero_le
  rcases eq_or_ne eg ∞ with hegtop | hegtop
  · rcases eq_or_ne (eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ) 0 with hK0 | hK0
    · have hf0 : f =ᵐ[μ] 0 :=
        (eOrliczDualNorm_eq_zero_iff hΦ.nComplement.isYoungFunction hf).1 hK0
      rw [integral_eq_zero_of_ae (hf0.mono fun x hx ↦ by simp [hx]), eNorm_zero]
      exact zero_le
    · rw [hegtop, ENNReal.mul_top hK0]; exact le_top
  · have heg0' : eLuxemburgNorm (toYoungFunction (nComplement Φ)) (g : α → ℂ) μ ≠ 0 := heg0
    have hegtop' : eLuxemburgNorm (toYoungFunction (nComplement Φ)) (g : α → ℂ) μ ≠ ∞ := hegtop
    lift eg to ℝ≥0 using hegtop with c hc
    have hc' : (c : ℝ≥0∞) = eLuxemburgNorm (toYoungFunction (nComplement Φ)) (g : α → ℂ) μ := hc
    have hc_pos : 0 < c := ENNReal.coe_pos.1 (hc ▸ pos_iff_ne_zero.2 heg0')
    let g₀ : α → ℝ := fun x ↦ ‖g x‖ / (c : ℝ)
    have hg₀_meas : AEStronglyMeasurable g₀ μ :=
      (continuous_id.div_const (c : ℝ)).comp_aestronglyMeasurable g.aestronglyMeasurable.norm
    have hg₀_mod : orliczModular (toYoungFunction (nComplement Φ)) g₀ μ ≤ 1 := by
      rw [orliczModular_def]
      have hnn : ∀ x, ‖g₀ x‖₊ = ‖g x‖₊ / c := fun x ↦ by
        ext; simp [g₀, NNReal.coe_div, coe_nnNorm]
      simp_rw [hnn]
      have hdiv := lintegral_div_eLuxemburgNorm_le_one hΦ.nComplement.isYoungFunction
        g.aestronglyMeasurable heg0' hegtop'
      rwa [← hc', ENNReal.toNNReal_coe] at hdiv
    have hdual_le : ∫⁻ x, ‖g₀ x‖ₑ * ‖f x‖ₑ ∂μ ≤
        eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ := by
      rw [eOrliczDualNorm_def]
      exact le_iSup_of_le g₀ (le_iSup_of_le hg₀_meas (le_iSup_of_le hg₀_mod le_rfl))
    have hmul_eq : ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ = (c : ℝ≥0∞) * ∫⁻ x, ‖g₀ x‖ₑ * ‖f x‖ₑ ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_congr fun x ↦ ?_
      have h1 : ‖g x‖ₑ = (c : ℝ≥0∞) * ‖g₀ x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        simp only [g₀, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) c.coe_nonneg)]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg,
          mul_div_cancel₀ _ (NNReal.coe_pos.2 hc_pos).ne']
      rw [h1]; ring
    calc ‖∫ x, (f x : ℂ) * g x ∂μ‖ₑ
        ≤ ∫⁻ x, ‖(f x : ℂ) * g x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := lintegral_congr fun x ↦ by
          rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, ofReal_norm]
      _ = (c : ℝ≥0∞) * ∫⁻ x, ‖g₀ x‖ₑ * ‖f x‖ₑ ∂μ := hmul_eq
      _ ≤ (c : ℝ≥0∞) * eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ :=
          mul_le_mul_of_nonneg_left hdual_le zero_le
      _ = eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ * (c : ℝ≥0∞) := by rw [mul_comm]

private lemma eLuxemburgNorm_le_eOrliczDualNorm {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f : α → ℝ} (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    eLuxemburgNorm (toYoungFunction Φ) f μ ≤
      eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ := by
  let f₀ : α → ℝ := hf.aestronglyMeasurable.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.aemeasurable.measurable_mk
  have hf₀_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.aemeasurable.ae_eq_mk
  let S : Set α := {x | f₀ x ≠ 0}
  have hS_meas : MeasurableSet S := hf₀_meas (measurableSet_singleton 0).compl
  have hf₀_mem : MemOrlicz (toYoungFunction Φ) f₀ μ := hf.congr_ae hf₀_ae
  obtain ⟨_, c₀, hc₀, hmod_c₀⟩ :=
    (inPaperOrliczSpace_iff_memOrlicz hΦ.isYoungFunction).2 hf₀_mem
  have hsf : SigmaFinite (μ.restrict S) := ⟨⟨{
    set := fun n ↦ Sᶜ ∪ {x | (n + 1 : ℝ)⁻¹ ≤ |f₀ x|}
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.restrict_apply' hS_meas, union_inter_distrib_right, compl_inter_self, empty_union]
      let δ : ℝ≥0 := ⟨(n + 1 : ℝ)⁻¹, inv_nonneg.2 (by positivity)⟩
      have hδ_pos : (0 : ℝ) < (δ : ℝ) := inv_pos.2 (by positivity)
      have hpos_val : 0 < toYoungFunction Φ (δ / c₀) := by
        rw [toYoungFunction_apply, ENNReal.ofReal_pos]
        exact hΦ.pos_of_ne_zero (div_pos hδ_pos (NNReal.coe_pos.2 hc₀)).ne'
      have hmarkov : toYoungFunction Φ (δ / c₀) *
          μ ({x | (n + 1 : ℝ)⁻¹ ≤ |f₀ x|} ∩ S) ≤ ∫⁻ x, toYoungFunction Φ (‖f₀ x‖₊ / c₀) ∂μ := by
        rw [← setLIntegral_const]
        refine (setLIntegral_le_lintegral _ _).trans'
          (setLIntegral_mono'
            ((measurableSet_le measurable_const (continuous_abs.measurable.comp hf₀_meas)).inter
              hS_meas) fun x hx ↦ ?_)
        refine hΦ.isYoungFunction.monotone (div_le_div_of_nonneg_right (NNReal.coe_le_coe.1 ?_)
          zero_le)
        change (n + 1 : ℝ)⁻¹ ≤ ‖f₀ x‖
        rw [Real.norm_eq_abs]
        exact hx.1
      exact ENNReal.lt_top_of_mul_ne_top_right (hmarkov.trans_lt hmod_c₀).ne hpos_val.ne'
    spanning := eq_univ_iff_forall.2 fun x ↦ by
      by_cases hxS : x ∈ S
      · have hpos : 0 < |f₀ x| := abs_pos.2 hxS
        obtain ⟨n, hn⟩ := exists_nat_gt |f₀ x|⁻¹
        refine mem_iUnion.2 ⟨n, Or.inr ?_⟩
        have hn1 : |f₀ x|⁻¹ ≤ (n + 1 : ℝ) := hn.le.trans (by linarith)
        exact (inv_le_comm₀ (by positivity) hpos).2 hn1
      · exact mem_iUnion.2 ⟨0, Or.inl hxS⟩
  }⟩⟩
  have hlux_eq : eLuxemburgNorm (toYoungFunction Φ) f₀ (μ.restrict S) =
      eLuxemburgNorm (toYoungFunction Φ) f₀ μ := by
    rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
    refine iInf_congr fun c ↦ iInf_congr fun _ ↦ ?_
    have hint_eq : ∫⁻ x, toYoungFunction Φ (‖f₀ x‖₊ / c) ∂(μ.restrict S) =
        ∫⁻ x, toYoungFunction Φ (‖f₀ x‖₊ / c) ∂μ := by
      rw [← lintegral_indicator hS_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · have hx0 : f₀ x = 0 := not_not.1 hx
        simp [hx, hx0, toYoungFunction_apply, hΦ.map_zero]
    rw [hint_eq]
  have hdual_le : eOrliczDualNorm (toYoungFunction (nComplement Φ)) f₀ (μ.restrict S) ≤
      eOrliczDualNorm (toYoungFunction (nComplement Φ)) f₀ μ := by
    rw [eOrliczDualNorm_def, eOrliczDualNorm_def]
    refine iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hmod ↦ ?_
    let g₁ : α → ℝ := S.indicator (hg.aemeasurable.mk g)
    have hg₁_meas : AEStronglyMeasurable g₁ μ :=
      (hg.aemeasurable.measurable_mk.indicator hS_meas).aestronglyMeasurable
    have hg₁_mod : orliczModular (toYoungFunction (nComplement Φ)) g₁ μ ≤ 1 := by
      rw [orliczModular_def] at hmod ⊢
      have heq1 : ∫⁻ x, toYoungFunction (nComplement Φ) ‖g₁ x‖₊ ∂μ =
          ∫⁻ x, toYoungFunction (nComplement Φ) ‖hg.aemeasurable.mk g x‖₊ ∂(μ.restrict S) := by
        rw [← lintegral_indicator hS_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ S <;> simp [g₁, hx, toYoungFunction_apply, hΦ.nComplement.map_zero]
      have heq2 : ∫⁻ x, toYoungFunction (nComplement Φ) ‖hg.aemeasurable.mk g x‖₊ ∂(μ.restrict S) =
          ∫⁻ x, toYoungFunction (nComplement Φ) ‖g x‖₊ ∂(μ.restrict S) :=
        lintegral_congr_ae (hg.aemeasurable.ae_eq_mk.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      exact (heq1.trans heq2).le.trans hmod
    have hpair_eq : ∫⁻ x, ‖g x‖ₑ * ‖f₀ x‖ₑ ∂(μ.restrict S) =
        ∫⁻ x, ‖g₁ x‖ₑ * ‖f₀ x‖ₑ ∂μ := by
      have heq_ae : ∫⁻ x, ‖g x‖ₑ * ‖f₀ x‖ₑ ∂(μ.restrict S) =
          ∫⁻ x, ‖hg.aemeasurable.mk g x‖ₑ * ‖f₀ x‖ₑ ∂(μ.restrict S) :=
        lintegral_congr_ae (hg.aemeasurable.ae_eq_mk.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [heq_ae, ← lintegral_indicator hS_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [g₁, hx]
    rw [hpair_eq]
    exact le_iSup_of_le g₁ (le_iSup_of_le hg₁_meas (le_iSup_of_le hg₁_mod le_rfl))
  have hdual_congr : eOrliczDualNorm (toYoungFunction (nComplement Φ)) f₀ μ =
      eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ := by
    rw [eOrliczDualNorm_def, eOrliczDualNorm_def]
    exact iSup_congr fun g ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
      lintegral_congr_ae (hf₀_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  calc eLuxemburgNorm (toYoungFunction Φ) f μ
      = eLuxemburgNorm (toYoungFunction Φ) f₀ μ := eLuxemburgNorm_congr_ae hf₀_ae
    _ = eLuxemburgNorm (toYoungFunction Φ) f₀ (μ.restrict S) := hlux_eq.symm
    _ ≤ eOrliczDualNorm (toYoungFunction (nComplement Φ)) f₀ (μ.restrict S) :=
        eLuxemburgNorm_le_eOrliczDualNorm_sigmaFinite hΦ
          hf₀_meas.aestronglyMeasurable
    _ ≤ eOrliczDualNorm (toYoungFunction (nComplement Φ)) f₀ μ := hdual_le
    _ = eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ := hdual_congr

/-- On any measure space `(α, μ)`, the Luxemburg norm and the variational Orlicz norm are
equivalent on `MemOrlicz (toYoungFunction Φ)`:
`‖f‖_{L^Φ} ≤ ‖f‖_{(L^Φ)} ≤ 2 ‖f‖_{L^Φ}`. -/
theorem luxemburgNorm_le_paperOrliczNorm_le_two_mul {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {f : α → ℝ} (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    MeasureTheory.luxemburgNorm Φ f μ ≤ paperOrliczNorm Φ f μ ∧
      paperOrliczNorm Φ f μ ≤ 2 * MeasureTheory.luxemburgNorm Φ f μ := by
  have h1 := eLuxemburgNorm_le_eOrliczDualNorm hΦ hf
  have h2 := eOrliczDualNorm_le_two_mul_eLuxemburgNorm hΦ hf.aestronglyMeasurable
  have htop : eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf.eLuxemburgNorm_lt_top.ne) h2
  refine ⟨?_, ?_⟩
  · rw [MeasureTheory.luxemburgNorm_def, paperOrliczNorm_def, orliczDualNorm_def]
    exact ENNReal.toReal_mono htop h1
  · rw [MeasureTheory.luxemburgNorm_def, paperOrliczNorm_def, orliczDualNorm_def]
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf.eLuxemburgNorm_lt_top.ne) h2

/-- On any measure space `(α, μ)`, `paperOrliczNorm Φ` satisfies definiteness
(`= 0 ↔ f =ᵐ[μ] 0`), scalar homogeneity, and the triangle inequality on
`MemOrlicz (toYoungFunction Φ)`. -/
theorem paperOrliczNorm_axioms {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {f g : α → ℝ} (hf : MemOrlicz (toYoungFunction Φ) f μ)
    (hg : MemOrlicz (toYoungFunction Φ) g μ) (c : ℝ) :
    (paperOrliczNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0) ∧
      paperOrliczNorm Φ (c • f) μ = |c| * paperOrliczNorm Φ f μ ∧
      paperOrliczNorm Φ (f + g) μ ≤ paperOrliczNorm Φ f μ + paperOrliczNorm Φ g μ := by
  have he_fin : ∀ {u : α → ℝ}, MemOrlicz (toYoungFunction Φ) u μ →
      eOrliczDualNorm (toYoungFunction (nComplement Φ)) u μ ≠ ∞ := fun hu ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hu.eLuxemburgNorm_lt_top.ne)
      (eOrliczDualNorm_le_two_mul_eLuxemburgNorm hΦ hu.aestronglyMeasurable)
  refine ⟨?_, ?_, ?_⟩
  · have hequiv := luxemburgNorm_le_paperOrliczNorm_le_two_mul hΦ hf
    have hlux0 : MeasureTheory.luxemburgNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0 := by
      rw [MeasureTheory.luxemburgNorm_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left hf.eLuxemburgNorm_lt_top.ne,
        eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.isYoungFunction hf.aestronglyMeasurable]
    refine ⟨fun h0 ↦ hlux0.1 (le_antisymm (hequiv.1.trans_eq h0)
      (by rw [MeasureTheory.luxemburgNorm_def]; exact ENNReal.toReal_nonneg)), fun hae ↦ ?_⟩
    have hl0 : MeasureTheory.luxemburgNorm Φ f μ = 0 := hlux0.2 hae
    refine le_antisymm ((hequiv.2.trans_eq (by rw [hl0, mul_zero]))) ?_
    rw [paperOrliczNorm_def, orliczDualNorm_def]; exact ENNReal.toReal_nonneg
  · rw [paperOrliczNorm_def, orliczDualNorm_const_smul, paperOrliczNorm_def]
  · have hadd_e : eOrliczDualNorm (toYoungFunction (nComplement Φ)) (f + g) μ ≤
        eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ +
          eOrliczDualNorm (toYoungFunction (nComplement Φ)) g μ := by
      rw [eOrliczDualNorm_def]
      refine iSup_le fun h ↦ iSup_le fun hh ↦ iSup_le fun hmod ↦ ?_
      have hpt : ∀ x, ‖h x‖ₑ * ‖(f + g) x‖ₑ ≤ ‖h x‖ₑ * ‖f x‖ₑ + ‖h x‖ₑ * ‖g x‖ₑ := fun x ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (eNorm_add_le (f x) (g x)) zero_le
      calc ∫⁻ x, ‖h x‖ₑ * ‖(f + g) x‖ₑ ∂μ
          ≤ ∫⁻ x, ‖h x‖ₑ * ‖f x‖ₑ + ‖h x‖ₑ * ‖g x‖ₑ ∂μ := lintegral_mono hpt
        _ = ∫⁻ x, ‖h x‖ₑ * ‖f x‖ₑ ∂μ + ∫⁻ x, ‖h x‖ₑ * ‖g x‖ₑ ∂μ :=
            lintegral_add_left' (hh.eNorm.mul hf.aestronglyMeasurable.eNorm)
              (fun x ↦ ‖h x‖ₑ * ‖g x‖ₑ)
        _ ≤ eOrliczDualNorm (toYoungFunction (nComplement Φ)) f μ +
              eOrliczDualNorm (toYoungFunction (nComplement Φ)) g μ :=
            add_le_add
              (le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le hmod le_rfl)))
              (le_iSup_of_le h (le_iSup_of_le hh (le_iSup_of_le hmod le_rfl)))
    rw [paperOrliczNorm_def, orliczDualNorm_def, paperOrliczNorm_def, orliczDualNorm_def,
      paperOrliczNorm_def, orliczDualNorm_def, ← ENNReal.toReal_add (he_fin hf) (he_fin hg)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨he_fin hf, he_fin hg⟩) hadd_e

end OrliczDualNormAndEquivalence

end Papers.arxiv_2610_38455
