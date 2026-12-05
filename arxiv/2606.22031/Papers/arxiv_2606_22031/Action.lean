module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.Preliminaries
public import PaperLib.Analysis.OrliczSobolev.Interval

import PaperLib.Analysis.OrliczSobolev.Duality
import PaperLib.Analysis.OrliczSobolev.IntervalCompactness
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Admissible Curves, Action Functional, Weak Semicontinuity, and Coercivity

Functional setup (`IsW1PhiCurve`, `admissibleClass`, `admissibleSet`, `actionOn`, `actionFun`,
`minAction`, `TendstoWeaklyW1PhiLoc`), weak and weak-star lower semicontinuity,
and action coercivity for `Piero-Renan_2026_.tex`.

## Main declarations

* `Papers.arxiv_2606_22031.IsW1PhiCurve`, `Papers.arxiv_2606_22031.admissibleClass`,
  `Papers.arxiv_2606_22031.admissibleSet`, `Papers.arxiv_2606_22031.actionOn`,
  `Papers.arxiv_2606_22031.actionFun`, `Papers.arxiv_2606_22031.minAction`,
  `Papers.arxiv_2606_22031.TendstoWeaklyW1PhiLoc`.
* `Papers.arxiv_2606_22031.actionOn_le_liminf_of_tendstoLocallyUniformly_weakStar`,
  `Papers.arxiv_2606_22031.actionOn_le_liminf_of_tendstoWeaklyW1PhiLoc`.
* `Papers.arxiv_2606_22031.actionCoercivityCoeff`,
  `Papers.arxiv_2606_22031.actionCoercivityFunc`,
  `Papers.arxiv_2606_22031.actionOn_Ioo_ge_of_sub_potential_ge`.

## Source correspondence

* `\label{l1}`, `\label{eq:1}`: Section 3.1.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Section 3.1a: Orlicz–Sobolev curves, admissible classes, and action functional -/

section CurveAndAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous curve `q : ℝ → E` with `MemW1PhiLoc q (deriv q) (nFunctionOfDensity ϕ)`. -/
def IsW1PhiCurve (ϕ : ℝ → ℝ) (q : ℝ → E) : Prop :=
  Continuous q ∧ MemW1PhiLoc q (deriv q) (nFunctionOfDensity ϕ)

theorem isW1PhiCurve_def (ϕ : ℝ → ℝ) (q : ℝ → E) :
    IsW1PhiCurve ϕ q = (Continuous q ∧ MemW1PhiLoc q (deriv q) (nFunctionOfDensity ϕ)) := rfl

@[simp, grind =]
theorem isW1PhiCurve_iff {ϕ : ℝ → ℝ} {q : ℝ → E} :
    IsW1PhiCurve ϕ q ↔ Continuous q ∧ MemW1PhiLoc q (deriv q) (nFunctionOfDensity ϕ) := Iff.rfl

theorem IsW1PhiCurve.continuous {ϕ : ℝ → ℝ} {q : ℝ → E} (h : IsW1PhiCurve ϕ q) :
    Continuous q := h.1

theorem IsW1PhiCurve.memW1PhiLoc {ϕ : ℝ → ℝ} {q : ℝ → E} (h : IsW1PhiCurve ϕ q) :
    MemW1PhiLoc q (deriv q) (nFunctionOfDensity ϕ) := h.2

theorem IsW1PhiCurve.of_memW1PhiLoc {ϕ : ℝ → ℝ} {q q' : ℝ → E} (hq : Continuous q)
    (h : MemW1PhiLoc q q' (nFunctionOfDensity ϕ)) : IsW1PhiCurve ϕ q :=
  ⟨hq, h.congr_ae EventuallyEq.rfl ((h.ae_hasDerivAt hq).mono fun _ ht ↦ ht.deriv.symm)⟩

theorem isW1PhiCurve_iff_exists_memW1PhiLoc {ϕ : ℝ → ℝ} {q : ℝ → E} :
    IsW1PhiCurve ϕ q ↔ ∃ q' : ℝ → E, Continuous q ∧ MemW1PhiLoc q q' (nFunctionOfDensity ϕ) :=
  ⟨fun h ↦ ⟨deriv q, h.1, h.2⟩, fun ⟨_, hq, h⟩ ↦ IsW1PhiCurve.of_memW1PhiLoc hq h⟩

namespace IsW1PhiCurve

theorem aestronglyMeasurable_deriv {ϕ : ℝ → ℝ} {q : ℝ → E} (h : IsW1PhiCurve ϕ q) :
    AEStronglyMeasurable (deriv q) volume := by
  simpa using h.memW1PhiLoc.hasWeakLineDerivOn_top.locallyIntegrableOn_deriv.aestronglyMeasurable

theorem ae_hasDerivAt {ϕ : ℝ → ℝ} {q : ℝ → E} (h : IsW1PhiCurve ϕ q) :
    ∀ᵐ t, HasDerivAt q (deriv q t) t :=
  h.memW1PhiLoc.ae_hasDerivAt h.continuous

theorem integral_eq_sub {ϕ : ℝ → ℝ} {q : ℝ → E} (h : IsW1PhiCurve ϕ q) (s t : ℝ) :
    ∫ r in s..t, deriv q r = q t - q s :=
  h.memW1PhiLoc.integral_eq_sub h.continuous s t

theorem absolutelyContinuousOnInterval {ϕ : ℝ → ℝ} {q : ℝ → E} (h : IsW1PhiCurve ϕ q)
    {a b : ℝ} (hab : a ≤ b) : AbsolutelyContinuousOnInterval q a b :=
  h.memW1PhiLoc.absolutelyContinuousOnInterval h.continuous hab

theorem const [CompleteSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    (c : E) : IsW1PhiCurve ϕ (fun _ ↦ c) :=
  IsW1PhiCurve.of_memW1PhiLoc continuous_const (MemW1PhiLoc.const hϕ.isNFunction c)

theorem translate {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {q : ℝ → E} (hq : IsW1PhiCurve ϕ q) (τ : ℝ) : IsW1PhiCurve ϕ (fun t ↦ q (t + τ)) :=
  IsW1PhiCurve.of_memW1PhiLoc (hq.continuous.comp (continuous_id.add continuous_const))
    (hq.memW1PhiLoc.translate hϕ.isNFunction τ)

theorem neg_comp {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {q : ℝ → E} (hq : IsW1PhiCurve ϕ q) : IsW1PhiCurve ϕ (fun t ↦ q (-t)) :=
  IsW1PhiCurve.of_memW1PhiLoc (hq.continuous.comp continuous_neg)
    (hq.memW1PhiLoc.neg_comp hϕ.isNFunction)

theorem add {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {q₁ q₂ : ℝ → E} (h₁ : IsW1PhiCurve ϕ q₁) (h₂ : IsW1PhiCurve ϕ q₂) :
    IsW1PhiCurve ϕ (q₁ + q₂) :=
  IsW1PhiCurve.of_memW1PhiLoc (h₁.continuous.add h₂.continuous)
    (h₁.memW1PhiLoc.add hϕ.isNFunction h₂.memW1PhiLoc)

theorem neg {ϕ : ℝ → ℝ} {q : ℝ → E} (h : IsW1PhiCurve ϕ q) : IsW1PhiCurve ϕ (-q) :=
  IsW1PhiCurve.of_memW1PhiLoc h.continuous.neg h.memW1PhiLoc.neg

theorem smul {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) (a : ℝ)
    {q : ℝ → E} (h : IsW1PhiCurve ϕ q) : IsW1PhiCurve ϕ (a • q) :=
  IsW1PhiCurve.of_memW1PhiLoc (h.continuous.const_smul a)
    (h.memW1PhiLoc.smul hϕ.isNFunction a)

theorem piecewise {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {q₁ q₂ : ℝ → E} {t₀ : ℝ} (h₁ : IsW1PhiCurve ϕ q₁) (h₂ : IsW1PhiCurve ϕ q₂)
    (heq : q₁ t₀ = q₂ t₀) :
    IsW1PhiCurve ϕ (fun t ↦ if t ≤ t₀ then q₁ t else q₂ t) :=
  IsW1PhiCurve.of_memW1PhiLoc
    (h₁.continuous.if_le h₂.continuous continuous_id continuous_const fun _ ht ↦ ht ▸ heq)
    (MemW1PhiLoc.piecewise hϕ.isNFunction h₁.continuous h₂.continuous
      h₁.memW1PhiLoc h₂.memW1PhiLoc heq)

theorem clampLeft {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {q : ℝ → E} (hq : IsW1PhiCurve ϕ q) (t₀ : ℝ) :
    IsW1PhiCurve ϕ (fun t ↦ if t ≤ t₀ then q t₀ else q t) :=
  have := hq.memW1PhiLoc.hasWeakLineDerivOn_top.completeSpace
  (const hϕ (q t₀)).piecewise hϕ hq rfl

theorem clampRight {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {q : ℝ → E} (hq : IsW1PhiCurve ϕ q) (t₀ : ℝ) :
    IsW1PhiCurve ϕ (fun t ↦ if t ≤ t₀ then q t else q t₀) :=
  have := hq.memW1PhiLoc.hasWeakLineDerivOn_top.completeSpace
  hq.piecewise hϕ (const hϕ (q t₀)) rfl

end IsW1PhiCurve

theorem deriv_piecewise_ae {q₁ q₂ q : ℝ → E} {t₀ : ℝ}
    (hq : q = fun t ↦ if t ≤ t₀ then q₁ t else q₂ t) :
    deriv q =ᵐ[volume] fun t ↦ if t ≤ t₀ then deriv q₁ t else deriv q₂ t := by
  subst hq
  filter_upwards [Measure.ae_ne volume t₀] with t ht
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp only [hlt.le, ↓reduceIte]
    exact EventuallyEq.deriv_eq
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by simp [hs.le])
  · simp only [not_le.2 hgt, ↓reduceIte]
    exact EventuallyEq.deriv_eq
      (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ by simp [not_le.2 hs])

/-- Affine curve `t ↦ (1 - t) • a + t • b` belongs to `IsW1PhiCurve ϕ`. -/
theorem isW1PhiCurve_segment [CompleteSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) (a b : E) :
    IsW1PhiCurve ϕ (fun t : ℝ ↦ (1 - t) • a + t • b) := by
  let q : ℝ → E := fun t ↦ (1 - t) • a + t • b
  let q' : ℝ → E := fun _ ↦ b - a
  have hd : ∀ t : ℝ, HasDerivAt q (b - a) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a
    have h2 := (hasDerivAt_id t).smul_const b
    convert h1.add h2 using 1
    · ext s; simp [q]
    · module
  have hcont_q : Continuous q := continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt
  refine IsW1PhiCurve.of_memW1PhiLoc hcont_q
    (MemW1PhiLoc.of_integral_eq_sub hϕ.isNFunction (u := q) (u' := q')
      (fun s t ↦ by
        dsimp only [q, q']
        rw [intervalIntegral.integral_const]
        module)
      (fun u v huv ↦ ?_) (fun u v _ ↦ memOrlicz_const_Ioo hϕ.isNFunction _ u v))
  have hcont : ContinuousOn q (Icc u v) :=
    (continuous_iff_continuousAt.2 fun t ↦ (hd t).continuousAt).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC u (left_mem_Icc.2 huv.le))
  have : Fact (IsNFunction (nFunctionOfDensity ϕ)) := ⟨hϕ.isNFunction⟩
  refine memOrlicz_of_orliczModular_le hϕ.isNFunction
    ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    (C := nFunctionOfDensity ϕ C * (volume (Ioo u v)).toReal) ?_
  rw [orliczModular_def]
  calc ∫⁻ t in Ioo u v, toYoungFunction (nFunctionOfDensity ϕ) ‖q t‖₊ ∂volume
      ≤ ∫⁻ _ in Ioo u v, ENNReal.ofReal (nFunctionOfDensity ϕ C) ∂volume := by
        refine setLIntegral_mono measurable_const fun t ht ↦ ?_
        rw [toYoungFunction_apply, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (hϕ.isNFunction.strictMonoOn_Ici.monotoneOn
          (norm_nonneg _) hC_nn (hC t (Ioo_subset_Icc_self ht)))
    _ = ENNReal.ofReal (nFunctionOfDensity ϕ C * (volume (Ioo u v)).toReal) := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (hϕ.isNFunction.nonneg C),
          ENNReal.ofReal_toReal measure_Ioo_lt_top.ne]

/-- Class `X_c = {q ∈ W^{1,Φ}_loc(ℝ; E) | ∀ t, c ≤ V (q t)}`. -/
def admissibleClass (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) : Set (ℝ → E) :=
  {q : ℝ → E | IsW1PhiCurve ϕ q ∧ ∀ t : ℝ, c ≤ V (q t)}

theorem admissibleClass_def (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) :
    admissibleClass ϕ V c = {q : ℝ → E | IsW1PhiCurve ϕ q ∧ ∀ t : ℝ, c ≤ V (q t)} := rfl

@[simp, grind =]
theorem mem_admissibleClass_iff {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {q : ℝ → E} :
    q ∈ admissibleClass ϕ V c ↔ IsW1PhiCurve ϕ q ∧ ∀ t : ℝ, c ≤ V (q t) := Iff.rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cInf_le_iff_of_bddBelow {V : E → ℝ} {q : ℝ → E} (hb : BddBelow (range (V ∘ q)))
    {c : ℝ} : c ≤ sInf (range (V ∘ q)) ↔ ∀ t : ℝ, c ≤ V (q t) :=
  ⟨fun h t ↦ h.trans (csInf_le hb ⟨t, rfl⟩),
    fun h ↦ le_csInf (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)⟩

/-- Admissible connection class `Γ_c` using `ℝ≥0∞`-valued `liminf` (immune to real defaults). -/
def admissibleSet (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E) : Set (ℝ → E) :=
  {q ∈ admissibleClass ϕ V c |
    liminf (fun t ↦ ENNReal.ofReal (Metric.infDist (q t) VcMinus)) atBot = 0 ∧
      liminf (fun t ↦ ENNReal.ofReal (Metric.infDist (q t) VcPlus)) atTop = 0}

theorem admissibleSet_def (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E) :
    admissibleSet ϕ V c VcMinus VcPlus =
      {q ∈ admissibleClass ϕ V c |
        liminf (fun t ↦ ENNReal.ofReal (Metric.infDist (q t) VcMinus)) atBot = 0 ∧
          liminf (fun t ↦ ENNReal.ofReal (Metric.infDist (q t) VcPlus)) atTop = 0} := rfl

@[simp, grind =]
theorem mem_admissibleSet_iff {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E}
    {q : ℝ → E} :
    q ∈ admissibleSet ϕ V c VcMinus VcPlus ↔
      q ∈ admissibleClass ϕ V c ∧
        liminf (fun t ↦ ENNReal.ofReal (Metric.infDist (q t) VcMinus)) atBot = 0 ∧
          liminf (fun t ↦ ENNReal.ofReal (Metric.infDist (q t) VcPlus)) atTop = 0 := Iff.rfl

theorem liminf_ofReal_eq_zero_iff_frequently {l : Filter ℝ} {f : ℝ → ℝ} :
    liminf (fun t ↦ ENNReal.ofReal (f t)) l = 0 ↔ ∀ ε > 0, ∃ᶠ t in l, f t < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ le_antisymm ?_ zero_le⟩
  · have hlt : liminf (fun t ↦ ENNReal.ofReal (f t)) l < ENNReal.ofReal ε := by
      simpa [h] using hε
    exact (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono fun t ht ↦
      (ENNReal.ofReal_lt_ofReal_iff hε).1 ht
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le' ((h (ε : ℝ) hε).mono fun t ht ↦
      (ENNReal.ofReal_le_ofReal ht.le).trans_eq ENNReal.ofReal_coe_nnreal)

theorem mem_admissibleSet_iff_frequently {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ}
    {VcMinus VcPlus : Set E} {q : ℝ → E} :
    q ∈ admissibleSet ϕ V c VcMinus VcPlus ↔
      q ∈ admissibleClass ϕ V c ∧
        (∀ ε > 0, ∃ᶠ t in atBot, Metric.infDist (q t) VcMinus < ε) ∧
        (∀ ε > 0, ∃ᶠ t in atTop, Metric.infDist (q t) VcPlus < ε) := by
  simp only [mem_admissibleSet_iff, liminf_ofReal_eq_zero_iff_frequently]

theorem admissibleSet_tendsto {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E}
    {q : ℝ → E} (hX : q ∈ admissibleClass ϕ V c)
    (hm : Tendsto (fun t ↦ Metric.infDist (q t) VcMinus) atBot (𝓝 0))
    (hp : Tendsto (fun t ↦ Metric.infDist (q t) VcPlus) atTop (𝓝 0)) :
    q ∈ admissibleSet ϕ V c VcMinus VcPlus :=
  mem_admissibleSet_iff_frequently.2 ⟨hX,
    fun _ hε ↦ (hm.eventually (Iio_mem_nhds hε)).frequently,
    fun _ hε ↦ (hp.eventually (Iio_mem_nhds hε)).frequently⟩

theorem admissibleSet_symm {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E} {q : ℝ → E}
    (hq : q ∈ admissibleSet ϕ V c VcMinus VcPlus) :
    (fun t ↦ q (-t)) ∈ admissibleSet ϕ V c VcPlus VcMinus := by
  rw [mem_admissibleSet_iff_frequently] at hq ⊢
  refine ⟨⟨hq.1.1.neg_comp hϕ, fun t ↦ hq.1.2 (-t)⟩,
    fun ε hε ↦ frequently_atBot.2 fun b ↦ ?_,
    fun ε hε ↦ frequently_atTop.2 fun b ↦ ?_⟩
  · obtain ⟨t, ht, h⟩ := frequently_atTop.1 (hq.2.2 ε hε) (-b)
    exact ⟨-t, by linarith, by simpa using h⟩
  · obtain ⟨t, ht, h⟩ := frequently_atBot.1 (hq.2.1 ε hε) (-b)
    exact ⟨-t, by linarith, by simpa using h⟩

theorem admissibleSet_translate {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E} {q : ℝ → E}
    (hq : q ∈ admissibleSet ϕ V c VcMinus VcPlus) (τ : ℝ) :
    (fun t ↦ q (t + τ)) ∈ admissibleSet ϕ V c VcMinus VcPlus := by
  rw [mem_admissibleSet_iff_frequently] at hq ⊢
  refine ⟨⟨hq.1.1.translate hϕ τ, fun t ↦ hq.1.2 (t + τ)⟩,
    fun ε hε ↦ frequently_atBot.2 fun b ↦ ?_,
    fun ε hε ↦ frequently_atTop.2 fun b ↦ ?_⟩
  · obtain ⟨t, ht, h⟩ := frequently_atBot.1 (hq.2.1 ε hε) (b + τ)
    exact ⟨t - τ, by linarith, by simpa [sub_add_cancel] using h⟩
  · obtain ⟨t, ht, h⟩ := frequently_atTop.1 (hq.2.2 ε hε) (b + τ)
    exact ⟨t - τ, by linarith, by simpa [sub_add_cancel] using h⟩

/-- Action functional `J_{c, I}(q)` on `I : Set ℝ` valued in `ℝ≥0∞`. -/
def actionOn (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (I : Set ℝ) (q : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ t in I, ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q t‖ + (V (q t) - c)) ∂volume

/-- Global action functional `J_c(q) = J_{c, ℝ}(q)`. -/
def actionFun (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (q : ℝ → E) : ℝ≥0∞ :=
  actionOn ϕ V c univ q

/-- Minimal action value `m_c = ⨅ q ∈ Γ_c, J_c(q)` in `ℝ≥0∞`. -/
def minAction (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E) : ℝ≥0∞ :=
  ⨅ q ∈ admissibleSet ϕ V c VcMinus VcPlus, actionFun ϕ V c q

theorem actionOn_def (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (I : Set ℝ) (q : ℝ → E) :
    actionOn ϕ V c I q =
      ∫⁻ t in I, ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q t‖ + (V (q t) - c)) ∂volume :=
  rfl

theorem actionFun_def (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (q : ℝ → E) :
    actionFun ϕ V c q = actionOn ϕ V c univ q := rfl

theorem minAction_def (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (VcMinus VcPlus : Set E) :
    minAction ϕ V c VcMinus VcPlus =
      ⨅ q ∈ admissibleSet ϕ V c VcMinus VcPlus, actionFun ϕ V c q := rfl

@[simp, grind =]
theorem actionOn_empty (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (q : ℝ → E) :
    actionOn ϕ V c ∅ q = 0 := by simp [actionOn_def]

@[simp, grind =]
theorem actionOn_univ (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (q : ℝ → E) :
    actionOn ϕ V c univ q = actionFun ϕ V c q := rfl

theorem actionOn_mono {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {I J : Set ℝ} (hIJ : I ⊆ J)
    (q : ℝ → E) : actionOn ϕ V c I q ≤ actionOn ϕ V c J q :=
  lintegral_mono' (Measure.restrict_mono hIJ le_rfl) le_rfl

theorem actionOn_le_actionFun {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} (I : Set ℝ) (q : ℝ → E) :
    actionOn ϕ V c I q ≤ actionFun ϕ V c q := actionOn_mono (subset_univ I) q

theorem actionOn_union_of_disjoint {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {s t : Set ℝ}
    (hd : Disjoint s t) (ht : MeasurableSet t) (q : ℝ → E) :
    actionOn ϕ V c (s ∪ t) q = actionOn ϕ V c s q + actionOn ϕ V c t q := by
  simp only [actionOn_def, Measure.restrict_union hd ht, lintegral_add_measure]

theorem actionOn_iUnion_of_pairwise_disjoint {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ}
    {s : ℕ → Set ℝ} (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    (hm : ∀ n, MeasurableSet (s n)) (q : ℝ → E) :
    actionOn ϕ V c (⋃ n, s n) q = ∑' n, actionOn ϕ V c (s n) q := by
  simp only [actionOn_def, Measure.restrict_iUnion hd hm, lintegral_sum_measure]

theorem actionOn_congr_set {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {s t : Set ℝ}
    (hst : s =ᵐ[volume] t) (q : ℝ → E) : actionOn ϕ V c s q = actionOn ϕ V c t q := by
  simp only [actionOn_def, Measure.restrict_congr_set hst]

theorem actionOn_congr_deriv_ae {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {I : Set ℝ}
    {q₁ q₂ : ℝ → E} (hq : ∀ t, q₁ t = q₂ t) (hd : deriv q₁ =ᵐ[volume.restrict I] deriv q₂) :
    actionOn ϕ V c I q₁ = actionOn ϕ V c I q₂ := by
  refine lintegral_congr_ae (hd.mono fun t ht ↦ ?_)
  dsimp only; rw [ht, hq t]

theorem actionOn_congr_on_ae {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    {q₁ q₂ : ℝ → E} (hq : ∀ t ∈ I, q₁ t = q₂ t)
    (hd : deriv q₁ =ᵐ[volume.restrict I] deriv q₂) :
    actionOn ϕ V c I q₁ = actionOn ϕ V c I q₂ := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hI, hd] with t ht hdt
  rw [hq t ht, hdt]

theorem actionOn_nonneg_toReal (ϕ : ℝ → ℝ) (V : E → ℝ) (c : ℝ) (I : Set ℝ) (q : ℝ → E) :
    0 ≤ (actionOn ϕ V c I q).toReal := ENNReal.toReal_nonneg

theorem actionOn_eq_add_lintegral_of_measurableSet {ϕ : ℝ → ℝ}
    (hΦ : IsNFunction (nFunctionOfDensity ϕ)) {V : E → ℝ} {c : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) {q : ℝ → E} (hq : IsW1PhiCurve ϕ q)
    (hpot : ∀ t ∈ I, c ≤ V (q t)) :
    actionOn ϕ V c I q =
      (∫⁻ t in I, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q t‖₊ ∂volume) +
        (∫⁻ t in I, ENNReal.ofReal (V (q t) - c) ∂volume) := by
  have h1_am :
      AEMeasurable (fun t ↦ toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q t‖₊)
        (volume.restrict I) :=
    (hΦ.isYoungFunction.measurable.comp_aemeasurable
      hq.aestronglyMeasurable_deriv.nnNorm.aemeasurable).restrict
  rw [actionOn_def, ← lintegral_add_left' h1_am]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hI] with t ht
  rw [toYoungFunction_apply, coe_nnNorm,
    ENNReal.ofReal_add (hΦ.nonneg _) (sub_nonneg.2 (hpot t ht))]

theorem actionOn_eq_add_lintegral {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ))
    {V : E → ℝ} {c : ℝ} {I : Set ℝ} {q : ℝ → E} (hq : IsW1PhiCurve ϕ q)
    (hpot : ∀ t, c ≤ V (q t)) :
    actionOn ϕ V c I q =
      (∫⁻ t in I, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q t‖₊ ∂volume) +
        (∫⁻ t in I, ENNReal.ofReal (V (q t) - c) ∂volume) := by
  rw [← Measure.restrict_toMeasurable_of_sfinite I, actionOn_def]
  have h1_am :
      AEMeasurable (fun t ↦ toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q t‖₊)
        (volume.restrict (toMeasurable volume I)) :=
    (hΦ.isYoungFunction.measurable.comp_aemeasurable
      hq.aestronglyMeasurable_deriv.nnNorm.aemeasurable).restrict
  rw [← lintegral_add_left' h1_am, Measure.restrict_toMeasurable_of_sfinite]
  refine lintegral_congr fun t ↦ ?_
  rw [toYoungFunction_apply, coe_nnNorm, ENNReal.ofReal_add (hΦ.nonneg _) (sub_nonneg.2 (hpot t))]

theorem actionFun_eq_add_lintegral {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ))
    {V : E → ℝ} {c : ℝ} {q : ℝ → E} (hq : IsW1PhiCurve ϕ q) (hpot : ∀ t, c ≤ V (q t)) :
    actionFun ϕ V c q =
      (∫⁻ t, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q t‖₊ ∂volume) +
        (∫⁻ t, ENNReal.ofReal (V (q t) - c) ∂volume) := by
  rw [actionFun_def, actionOn_eq_add_lintegral hΦ hq hpot, Measure.restrict_univ]

theorem integrableOn_nFunction_deriv_of_actionOn_lt_top {ϕ : ℝ → ℝ}
    (hΦ : IsNFunction (nFunctionOfDensity ϕ)) {V : E → ℝ} {c : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) {q : ℝ → E} (hq : IsW1PhiCurve ϕ q) (hpot : ∀ t ∈ I, c ≤ V (q t))
    (hfin : actionOn ϕ V c I q < ⊤) :
    IntegrableOn (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖) I volume := by
  rw [actionOn_eq_add_lintegral_of_measurableSet hΦ hI hq hpot, ENNReal.add_lt_top] at hfin
  refine (lintegral_ofReal_ne_top_iff_integrable
    (hΦ.continuous.comp_aestronglyMeasurable hq.aestronglyMeasurable_deriv.norm.restrict)
    (Eventually.of_forall fun _ ↦ hΦ.nonneg _)).1 ?_
  simpa only [toYoungFunction_apply, coe_nnNorm] using hfin.1.ne

theorem integrableOn_sub_of_actionOn_lt_top {ϕ : ℝ → ℝ}
    (hΦ : IsNFunction (nFunctionOfDensity ϕ)) {V : E → ℝ} (hV : Continuous V) {c : ℝ}
    {I : Set ℝ} (hI : MeasurableSet I) {q : ℝ → E} (hq : IsW1PhiCurve ϕ q)
    (hpot : ∀ t ∈ I, c ≤ V (q t)) (hfin : actionOn ϕ V c I q < ⊤) :
    IntegrableOn (fun t ↦ V (q t) - c) I volume := by
  rw [actionOn_eq_add_lintegral_of_measurableSet hΦ hI hq hpot, ENNReal.add_lt_top] at hfin
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((hV.comp hq.continuous).sub continuous_const).aestronglyMeasurable.restrict
    (ae_restrict_mem hI |>.mono fun t ht ↦ sub_nonneg.2 (hpot t ht))).1 hfin.2.ne

theorem actionOn_eq_ofReal_integral {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ))
    {V : E → ℝ} (hV : Continuous V) {c : ℝ} {I : Set ℝ} (hI : MeasurableSet I) {q : ℝ → E}
    (hq : IsW1PhiCurve ϕ q) (hpot : ∀ t ∈ I, c ≤ V (q t)) (hfin : actionOn ϕ V c I q < ⊤) :
    actionOn ϕ V c I q =
      ENNReal.ofReal (∫ t in I, (nFunctionOfDensity ϕ ‖deriv q t‖ + (V (q t) - c)) ∂volume) := by
  have hint : IntegrableOn (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖ + (V (q t) - c)) I volume :=
    (integrableOn_nFunction_deriv_of_actionOn_lt_top hΦ hI hq hpot hfin).add
      (integrableOn_sub_of_actionOn_lt_top hΦ hV hI hq hpot hfin)
  rw [actionOn_def, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem hI).mono fun t ht ↦ add_nonneg (hΦ.nonneg _) (sub_nonneg.2 (hpot t ht)))]

theorem actionOn_Ioo_neg_comp {ϕ : ℝ → ℝ} {V : E → ℝ} {c a b : ℝ} {q : ℝ → E} :
    actionOn ϕ V c (Ioo (-b) (-a)) (fun t ↦ q (-t)) = actionOn ϕ V c (Ioo a b) q := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioo a b = Ioo (-b) (-a) := by
    ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun t : ℝ ↦ -t) (volume.restrict (Ioo (-b) (-a)))
      (volume.restrict (Ioo a b)) :=
    hpre ▸ (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage measurableSet_Ioo
  have hderiv : ∀ t, deriv (fun s ↦ q (-s)) t = -deriv q (-t) := fun t ↦ deriv_comp_neg q t
  rw [actionOn_def, actionOn_def]
  simp_rw [hderiv, norm_neg]
  exact hmp.lintegral_comp_emb measurableEmbedding_neg
    (fun t ↦ ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q t‖ + (V (q t) - c)))

theorem actionFun_neg_comp {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {q : ℝ → E} :
    actionFun ϕ V c (fun t ↦ q (-t)) = actionFun ϕ V c q := by
  have hderiv : ∀ t, deriv (fun s ↦ q (-s)) t = -deriv q (-t) := fun t ↦ deriv_comp_neg q t
  rw [actionFun_def, actionFun_def, actionOn_def, actionOn_def, Measure.restrict_univ]
  simp_rw [hderiv, norm_neg]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
    measurableEmbedding_neg
    (fun t ↦ ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q t‖ + (V (q t) - c)))

theorem actionFun_translate {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ} {q : ℝ → E} (τ : ℝ) :
    actionFun ϕ V c (fun t ↦ q (t + τ)) = actionFun ϕ V c q := by
  have hderiv : ∀ t, deriv (fun s ↦ q (s + τ)) t = deriv q (t + τ) := fun t ↦
    deriv_comp_add_const q τ t
  rw [actionFun_def, actionFun_def, actionOn_def, actionOn_def, Measure.restrict_univ]
  simp_rw [hderiv]
  exact (measurePreserving_add_right (volume : Measure ℝ) τ).lintegral_comp_emb
    (measurableEmbedding_addRight τ)
    (fun t ↦ ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q t‖ + (V (q t) - c)))

end CurveAndAction

/-! ### Section 3.1b: Weak and weak-star lower semicontinuity -/

section WeakLSC

private lemma add_le_liminf_ennreal {ι : Type*} {f : Filter ι} (u v : ι → ℝ≥0∞) :
    liminf u f + liminf v f ≤ liminf (u + v) f := by
  by_cases hu : liminf u f = 0
  · rw [hu, zero_add]; exact liminf_le_liminf (Eventually.of_forall fun _ ↦ le_add_self)
  by_cases hv : liminf v f = 0
  · rw [hv, add_zero]; exact liminf_le_liminf (Eventually.of_forall fun _ ↦ le_self_add)
  have hu_pos : 0 < liminf u f := pos_iff_ne_zero.2 hu
  have hv_pos : 0 < liminf v f := pos_iff_ne_zero.2 hv
  have hsup : ∀ x : ℝ≥0∞, 0 < x → (⨆ a : {a : ℝ≥0∞ // a < x}, a.1) = x := fun x hx ↦
    le_antisymm (iSup_le fun a ↦ a.2.le) (by
      by_contra hlt; push Not at hlt
      obtain ⟨y, hy1, hy2⟩ := exists_between hlt
      exact absurd (le_iSup (fun a : {a : ℝ≥0∞ // a < x} ↦ a.1) ⟨y, hy2⟩) hy1.not_ge)
  have : Nonempty {a : ℝ≥0∞ // a < liminf u f} := ⟨⟨0, hu_pos⟩⟩
  have : Nonempty {b : ℝ≥0∞ // b < liminf v f} := ⟨⟨0, hv_pos⟩⟩
  conv_lhs => rw [← hsup _ hu_pos, ← hsup _ hv_pos]
  rw [ENNReal.iSup_add]; refine iSup_le fun a ↦ ?_
  rw [ENNReal.add_iSup]; refine iSup_le fun b ↦ ?_
  exact le_liminf_of_le (by isBoundedDefault) <|
    ((eventually_lt_of_lt_liminf a.2).and (eventually_lt_of_lt_liminf b.2)).mono fun _ hx ↦
      add_le_add hx.1.le hx.2.le

private lemma continuousOn_eqOn_Icc_of_ae_eq_Ioo {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {f₁ f₂ : ℝ → E} (hf₁ : ContinuousOn f₁ (Icc a b))
    (hf₂ : ContinuousOn f₂ (Icc a b)) (hae : f₁ =ᵐ[volume.restrict (Ioo a b)] f₂) :
    EqOn f₁ f₂ (Icc a b) := by
  have hIoo : EqOn f₁ f₂ (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo (hf₁.mono Ioo_subset_Icc_self)
      (hf₂.mono Ioo_subset_Icc_self)
  have hK : IsClosed {t ∈ Icc a b | f₁ t = f₂ t} := by
    have heq : {t ∈ Icc a b | f₁ t = f₂ t} = Icc a b ∩ (fun t ↦ f₁ t - f₂ t) ⁻¹' {0} := by
      ext t; simp [sub_eq_zero]
    rw [heq]
    exact (hf₁.sub hf₂).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hsub := hK.closure_subset_iff.2 fun t ht ↦ ⟨Ioo_subset_Icc_self ht, hIoo ht⟩
  rw [closure_Ioo hab.ne] at hsub
  exact fun t ht ↦ (hsub ht).2

private def intervalEvalCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    W1PhiInterval E Φ a b →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun u := W1PhiInterval.continuousRep u t
      map_add' u v := continuousOn_eqOn_Icc_of_ae_eq_Ioo hab
        (W1PhiInterval.continuousOn_continuousRep (u + v))
        ((W1PhiInterval.continuousOn_continuousRep u).add
          (W1PhiInterval.continuousOn_continuousRep v))
        ((W1PhiInterval.continuousRep_ae_eq (u + v)).symm.trans <|
          (OrliczSpace.coeFn_add (W1PhiInterval.value u) (W1PhiInterval.value v)).trans <|
            (W1PhiInterval.continuousRep_ae_eq u).add (W1PhiInterval.continuousRep_ae_eq v)) ht
      map_smul' c u := continuousOn_eqOn_Icc_of_ae_eq_Ioo hab
        (W1PhiInterval.continuousOn_continuousRep (c • u))
        ((W1PhiInterval.continuousOn_continuousRep u).const_smul c)
        ((W1PhiInterval.continuousRep_ae_eq (c • u)).symm.trans <|
          (OrliczSpace.coeFn_smul c (W1PhiInterval.value u)).trans <|
            (W1PhiInterval.continuousRep_ae_eq u).const_smul c) ht }
    (((b - a)⁻¹ + 1) * orliczIntervalModulus Φ (b - a)) fun u ↦ by
      have h1 := W1PhiInterval.norm_continuousRep_le_orlicz u hab ht
      have hba : 0 ≤ (b - a)⁻¹ := inv_nonneg.2 (sub_pos.2 hab).le
      have hm := orliczIntervalModulus_nonneg hΦ.out (b - a)
      have hval : (b - a)⁻¹ * ‖W1PhiInterval.value u‖ + ‖W1PhiInterval.deriv u‖ ≤
          ((b - a)⁻¹ + 1) * ‖u‖ := by
        nlinarith [W1PhiInterval.norm_value_le_norm u, W1PhiInterval.norm_deriv_le_norm u]
      exact h1.trans (by nlinarith)

private lemma intervalEvalCLM_toW1PhiInterval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) {q q' : ℝ → E} (hq_cont : Continuous q)
    (hq : MemW1PhiLoc q q' Φ) :
    intervalEvalCLM hab ht (hq.toW1PhiInterval a b) = q t :=
  (continuousOn_eqOn_Icc_of_ae_eq_Ioo hab
    (W1PhiInterval.continuousOn_continuousRep (hq.toW1PhiInterval a b))
    hq_cont.continuousOn
    ((W1PhiInterval.continuousRep_ae_eq (hq.toW1PhiInterval a b)).symm.trans
      (hq.value_toW1PhiInterval_ae a b))) ht

/-- Weak convergence `qₙ ⇀ q₀` in `W^{1, Φ}_loc(ℝ; E)`: for every bounded interval `a < b`,
the restrictions to `W1PhiInterval E (nFunctionOfDensity ϕ) a b` converge weakly. -/
def TendstoWeaklyW1PhiLoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ϕ : ℝ → ℝ) (q : ℕ → ℝ → E) (q₀ : ℝ → E) : Prop :=
  IsNFunction (nFunctionOfDensity ϕ) ∧ (∀ n, IsW1PhiCurve ϕ (q n)) ∧ IsW1PhiCurve ϕ q₀ ∧
    ∀ [Fact (IsNFunction (nFunctionOfDensity ϕ))]
      (hqn : ∀ n, IsW1PhiCurve ϕ (q n)) (hq₀ : IsW1PhiCurve ϕ q₀) (a b : ℝ), a < b →
      ∀ Λ : StrongDual ℝ (W1PhiInterval E (nFunctionOfDensity ϕ) a b),
        Tendsto (fun n ↦ Λ ((hqn n).memW1PhiLoc.toW1PhiInterval a b)) atTop
          (𝓝 (Λ (hq₀.memW1PhiLoc.toW1PhiInterval a b)))

/-- Semicontinuity of `actionOn` under locally uniform convergence and Orlicz modular lower
semicontinuity. -/
theorem actionOn_le_liminf_of_tendstoLocallyUniformly_weakStar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ))
    {V : E → ℝ} (hV : Continuous V) {c : ℝ} {I : Set ℝ} {q : ℕ → ℝ → E} {q₀ : ℝ → E}
    (hqn : ∀ n, q n ∈ admissibleClass ϕ V c) (hq₀ : IsW1PhiCurve ϕ q₀)
    (hq_unif : TendstoLocallyUniformly q q₀ atTop)
    (hlsc : ∀ s : Set ℝ, MeasurableSet s →
      ∫⁻ t in s, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q₀ t‖₊ ∂volume ≤
        liminf (fun n ↦ ∫⁻ t in s, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv (q n) t‖₊
          ∂volume) atTop) :
    actionOn ϕ V c I q₀ ≤ liminf (fun n ↦ actionOn ϕ V c I (q n)) atTop := by
  have hpt : ∀ t : ℝ, Tendsto (fun n ↦ q n t) atTop (𝓝 (q₀ t)) := fun t ↦
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_singleton).1
      hq_unif.tendstoLocallyUniformlyOn).tendsto_at (mem_singleton t)
  have hpot₀ : ∀ t : ℝ, c ≤ V (q₀ t) := fun t ↦
    ge_of_tendsto ((hV.continuousAt).tendsto.comp (hpt t))
      (Eventually.of_forall fun n ↦ (hqn n).2 t)
  let J : Set ℝ := toMeasurable volume I
  have hJ : MeasurableSet J := measurableSet_toMeasurable volume I
  have hpot_lim : ∫⁻ t in J, ENNReal.ofReal (V (q₀ t) - c) ∂volume ≤
      liminf (fun n ↦ ∫⁻ t in J, ENNReal.ofReal (V (q n t) - c) ∂volume) atTop := by
    have hae : ∀ t, ENNReal.ofReal (V (q₀ t) - c) =
        liminf (fun n ↦ ENNReal.ofReal (V (q n t) - c)) atTop := fun t ↦
      ((ENNReal.continuous_ofReal.comp
        (hV.sub continuous_const)).tendsto (q₀ t)).comp (hpt t) |>.liminf_eq.symm
    simpa only [hae] using lintegral_liminf_le' (μ := volume.restrict J)
      (f := fun n t ↦ ENNReal.ofReal (V (q n t) - c)) fun n ↦
        (ENNReal.continuous_ofReal.comp
          ((hV.comp (hqn n).1.continuous).sub continuous_const)).measurable.aemeasurable
  have heq₀ : actionOn ϕ V c I q₀ = actionOn ϕ V c J q₀ := by
    rw [actionOn_def, actionOn_def, Measure.restrict_toMeasurable_of_sfinite I]
  have heqn : ∀ n, actionOn ϕ V c I (q n) = actionOn ϕ V c J (q n) := fun n ↦ by
    rw [actionOn_def, actionOn_def, Measure.restrict_toMeasurable_of_sfinite I]
  rw [heq₀]; simp_rw [heqn]
  rw [actionOn_eq_add_lintegral_of_measurableSet hΦ hJ hq₀ fun t _ ↦ hpot₀ t]
  simp_rw [fun n ↦ actionOn_eq_add_lintegral_of_measurableSet hΦ hJ (hqn n).1
    fun t _ ↦ (hqn n).2 t]
  exact (add_le_add (hlsc J hJ) hpot_lim).trans (add_le_liminf_ennreal _ _)

/-- Weak lower semicontinuity of `actionOn ϕ V c I` in `W^{1, Φ}_loc`. -/
theorem actionOn_le_liminf_of_tendstoWeaklyW1PhiLoc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {V : E → ℝ} (hV : Continuous V)
    {c : ℝ} {I : Set ℝ} {q : ℕ → ℝ → E} {q₀ : ℝ → E}
    (hqn : ∀ n, q n ∈ admissibleClass ϕ V c) (h_wk : TendstoWeaklyW1PhiLoc ϕ q q₀) :
    actionOn ϕ V c I q₀ ≤ liminf (fun n ↦ actionOn ϕ V c I (q n)) atTop := by
  obtain ⟨hΦ, hqn_c, hq₀_c, hlim⟩ := h_wk
  have : Fact (IsNFunction (nFunctionOfDensity ϕ)) := ⟨hΦ⟩
  let basis := stdOrthonormalBasis ℝ E
  have hpt : ∀ t : ℝ, Tendsto (fun n ↦ q n t) atTop (𝓝 (q₀ t)) := fun t ↦ by
    let a := t - 1; let b := t + 1
    have hab : a < b := by linarith
    have ht : t ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hcoord : ∀ i : Fin (Module.finrank ℝ E),
        Tendsto (fun n ↦ ⟪basis i, q n t⟫_ℝ) atTop (𝓝 ⟪basis i, q₀ t⟫_ℝ) := fun i ↦ by
      let Λ : StrongDual ℝ (W1PhiInterval E (nFunctionOfDensity ϕ) a b) :=
        (innerSL ℝ (basis i)).comp (intervalEvalCLM hab ht)
      have heval : (fun n ↦ Λ ((hqn_c n).memW1PhiLoc.toW1PhiInterval a b)) =
          fun n ↦ ⟪basis i, q n t⟫_ℝ := by
        funext n
        simp only [Λ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          intervalEvalCLM_toW1PhiInterval hab ht (hqn_c n).continuous (hqn_c n).memW1PhiLoc]
      have heval₀ : Λ (hq₀_c.memW1PhiLoc.toW1PhiInterval a b) = ⟪basis i, q₀ t⟫_ℝ := by
        simp only [Λ, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          intervalEvalCLM_toW1PhiInterval hab ht hq₀_c.continuous hq₀_c.memW1PhiLoc]
      simpa only [heval, heval₀] using hlim hqn_c hq₀_c a b hab Λ
    have hsum : ∀ x : E, x = ∑ i, ⟪basis i, x⟫_ℝ • basis i := fun x ↦ (basis.sum_repr' x).symm
    rw [hsum (q₀ t)]
    exact (tendsto_finsetSum _ fun i _ ↦ (hcoord i).smul_const (basis i)).congr
      fun n ↦ (hsum (q n t)).symm
  have hpot₀ : ∀ t : ℝ, c ≤ V (q₀ t) := fun t ↦
    ge_of_tendsto (hV.continuousAt.tendsto.comp (hpt t)) (Eventually.of_forall fun n ↦ (hqn n).2 t)
  let J : Set ℝ := toMeasurable volume I
  have hJ : MeasurableSet J := measurableSet_toMeasurable volume I
  let K (k : ℕ) : Set ℝ := J ∩ Ioo (-(k + 1 : ℝ)) (k + 1)
  have hK_meas : ∀ k, MeasurableSet (K k) := fun k ↦ hJ.inter measurableSet_Ioo
  have hK_mod : ∀ k,
      ∫⁻ t in K k, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv q₀ t‖₊ ∂volume ≤
        liminf (fun n ↦ ∫⁻ t in K k, toYoungFunction (nFunctionOfDensity ϕ) ‖deriv (q n) t‖₊
          ∂volume) atTop := fun k ↦ by
    let a := -(k + 1 : ℝ); let b := (k + 1 : ℝ)
    have hab : a < b := by linarith [k.cast_nonneg (α := ℝ)]
    let u : ℕ → OrliczSpace E (nFunctionOfDensity ϕ) (volume.restrict (Ioo a b)) := fun n ↦
      W1PhiInterval.deriv ((hqn_c n).memW1PhiLoc.toW1PhiInterval a b)
    let u₀ : OrliczSpace E (nFunctionOfDensity ϕ) (volume.restrict (Ioo a b)) :=
      W1PhiInterval.deriv (hq₀_c.memW1PhiLoc.toW1PhiInterval a b)
    have hws : ∀ v : orliczClosure E (nComplement (nFunctionOfDensity ϕ))
        (volume.restrict (Ioo a b)),
        Tendsto (fun n ↦ ∫ t in Ioo a b, ⟪u n t, v.1 t⟫_ℝ ∂volume) atTop
          (𝓝 (∫ t in Ioo a b, ⟪u₀ t, v.1 t⟫_ℝ ∂volume)) := fun v ↦ by
      let Λ : StrongDual ℝ (W1PhiInterval E (nFunctionOfDensity ϕ) a b) :=
        (ContinuousLinearMap.apply ℝ ℝ v).comp
          (OrliczSpace.orliczClosurePairing.comp W1PhiInterval.derivCLM)
      have heval : (fun n ↦ Λ ((hqn_c n).memW1PhiLoc.toW1PhiInterval a b)) =
          fun n ↦ ∫ t in Ioo a b, ⟪u n t, v.1 t⟫_ℝ ∂volume := by
        funext n; rfl
      have heval₀ : Λ (hq₀_c.memW1PhiLoc.toW1PhiInterval a b) =
          ∫ t in Ioo a b, ⟪u₀ t, v.1 t⟫_ℝ ∂volume := rfl
      simpa only [heval, heval₀] using hlim hqn_c hq₀_c a b hab Λ
    have hlsc_ab := OrliczSpace.orliczModular_restrict_le_liminf_of_weakStar (hK_meas k) hws
    have hres : (volume.restrict (Ioo a b)).restrict (K k) = volume.restrict (K k) := by
      rw [Measure.restrict_restrict (hK_meas k), inter_eq_left.2 inter_subset_right]
    simp_rw [orliczModular_def, hres] at hlsc_ab
    have hae₀ : deriv q₀ =ᵐ[volume.restrict (K k)] u₀ :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (hq₀_c.memW1PhiLoc.deriv_toW1PhiInterval_ae a b).symm
    have haen : ∀ n, deriv (q n) =ᵐ[volume.restrict (K k)] u n := fun n ↦
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        ((hqn_c n).memW1PhiLoc.deriv_toW1PhiInterval_ae a b).symm
    refine (lintegral_congr_ae (hae₀.mono fun _ ht ↦
      congrArg (fun x : E ↦ toYoungFunction (nFunctionOfDensity ϕ) ‖x‖₊) ht)).trans_le ?_
    refine hlsc_ab.trans_eq ?_; congr 1; funext n
    exact lintegral_congr_ae ((haen n).symm.mono fun _ ht ↦
      congrArg (fun x : E ↦ toYoungFunction (nFunctionOfDensity ϕ) ‖x‖₊) ht)
  have hK_act : ∀ k, actionOn ϕ V c (K k) q₀ ≤ liminf (fun n ↦ actionOn ϕ V c I (q n)) atTop :=
    fun k ↦ by
      have hpot_lim : ∫⁻ t in K k, ENNReal.ofReal (V (q₀ t) - c) ∂volume ≤
          liminf (fun n ↦ ∫⁻ t in K k, ENNReal.ofReal (V (q n t) - c) ∂volume) atTop := by
        have hae : ∀ t, ENNReal.ofReal (V (q₀ t) - c) =
            liminf (fun n ↦ ENNReal.ofReal (V (q n t) - c)) atTop := fun t ↦
          ((ENNReal.continuous_ofReal.comp
            (hV.sub continuous_const)).tendsto (q₀ t)).comp (hpt t) |>.liminf_eq.symm
        simpa only [hae] using lintegral_liminf_le' (μ := volume.restrict (K k))
          (f := fun n t ↦ ENNReal.ofReal (V (q n t) - c)) fun n ↦
            (ENNReal.continuous_ofReal.comp
              ((hV.comp (hqn n).1.continuous).sub continuous_const)).measurable.aemeasurable
      rw [actionOn_eq_add_lintegral_of_measurableSet hΦ (hK_meas k) hq₀_c fun t _ ↦ hpot₀ t]
      refine ((add_le_add (hK_mod k) hpot_lim).trans (add_le_liminf_ennreal _ _)).trans ?_
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [← actionOn_eq_add_lintegral_of_measurableSet hΦ (hK_meas k) (hqn n).1
        fun t _ ↦ (hqn n).2 t,
        show actionOn ϕ V c I (q n) = actionOn ϕ V c J (q n) by
          rw [actionOn_def, actionOn_def, Measure.restrict_toMeasurable_of_sfinite I]]
      exact actionOn_mono inter_subset_left (q n)
  let g₀ : ℝ → E := hq₀_c.aestronglyMeasurable_deriv.mk (deriv q₀)
  have hg₀_ae : deriv q₀ =ᵐ[volume] g₀ := hq₀_c.aestronglyMeasurable_deriv.ae_eq_mk
  have hg₀_sm : StronglyMeasurable g₀ := hq₀_c.aestronglyMeasurable_deriv.stronglyMeasurable_mk
  let fn : ℕ → ℝ → ℝ≥0∞ := fun k ↦
    (K k).indicator fun t ↦ ENNReal.ofReal (nFunctionOfDensity ϕ ‖g₀ t‖ + (V (q₀ t) - c))
  have heq_g₀ : actionOn ϕ V c I q₀ =
      ∫⁻ t in J, ENNReal.ofReal (nFunctionOfDensity ϕ ‖g₀ t‖ + (V (q₀ t) - c)) ∂volume := by
    rw [show actionOn ϕ V c I q₀ = actionOn ϕ V c J q₀ by
        rw [actionOn_def, actionOn_def, Measure.restrict_toMeasurable_of_sfinite I],
      actionOn_def]
    exact lintegral_congr_ae ((ae_restrict_of_ae hg₀_ae).mono fun t ht ↦ by
      change ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q₀ t‖ + (V (q₀ t) - c)) =
        ENNReal.ofReal (nFunctionOfDensity ϕ ‖g₀ t‖ + (V (q₀ t) - c))
      rw [ht])
  have hsup : actionOn ϕ V c I q₀ = ∫⁻ t, ⨆ k, fn k t ∂volume := by
    rw [heq_g₀, ← lintegral_indicator hJ]
    refine lintegral_congr fun t ↦ ?_
    by_cases htJ : t ∈ J
    · obtain ⟨k₀, hk₀⟩ := exists_nat_gt |t|
      have htK : t ∈ K k₀ := ⟨htJ, abs_lt.1 (hk₀.trans (lt_add_one _))⟩
      refine le_antisymm ?_ (iSup_le fun k ↦ by
        by_cases hk : t ∈ K k <;> simp [fn, htJ, hk])
      rw [indicator_of_mem htJ]
      exact (le_iSup (fun k ↦ fn k t) k₀).trans_eq' (by simp [fn, htK])
    · simp [fn, K, htJ]
  have hfn_meas : ∀ k, Measurable (fn k) := fun k ↦
    (ENNReal.continuous_ofReal.measurable.comp
      ((hΦ.continuous.measurable.comp hg₀_sm.norm.measurable).add
        ((hV.comp hq₀_c.continuous).measurable.sub measurable_const))).indicator (hK_meas k)
  have hfn_mono : Monotone fn := fun k₁ k₂ hk t ↦ by
    by_cases h1 : t ∈ K k₁
    · have hk' : (k₁ : ℝ) ≤ k₂ := Nat.cast_le.2 hk
      have h2 : t ∈ K k₂ := ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩
      simp [fn, h1, h2]
    · simp [fn, h1]
  rw [hsup, lintegral_iSup hfn_meas hfn_mono]
  refine iSup_le fun k ↦ ?_
  rw [lintegral_indicator (hK_meas k)]
  calc ∫⁻ t in K k, ENNReal.ofReal (nFunctionOfDensity ϕ ‖g₀ t‖ + (V (q₀ t) - c)) ∂volume
      = actionOn ϕ V c (K k) q₀ :=
        lintegral_congr_ae ((ae_restrict_of_ae hg₀_ae.symm).mono fun t ht ↦ by
          change ENNReal.ofReal (nFunctionOfDensity ϕ ‖g₀ t‖ + (V (q₀ t) - c)) =
            ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q₀ t‖ + (V (q₀ t) - c))
          rw [ht])
    _ ≤ liminf (fun n ↦ actionOn ϕ V c I (q n)) atTop := hK_act k

end WeakLSC

/-! ### Section 3.1c: Action coercivity -/

section ActionCoercivity

/-- Coercivity coefficient `λ_d = min {d ^ ((ℓ - 1) / ℓ), d ^ ((m - 1) / m)}` from `\label{l4}`. -/
def actionCoercivityCoeff (ℓ m d : ℝ) : ℝ :=
  min (d ^ ((ℓ - 1) / ℓ)) (d ^ ((m - 1) / m))

/-- Coercivity displacement envelope `H(s) = min {Φ(s) ^ (1 / ℓ), Φ(s) ^ (1 / m)}` from
`\label{l4}`. -/
def actionCoercivityFunc (ϕ : ℝ → ℝ) (ℓ m s : ℝ) : ℝ :=
  min (nFunctionOfDensity ϕ s ^ (1 / ℓ)) (nFunctionOfDensity ϕ s ^ (1 / m))

theorem actionCoercivityCoeff_def (ℓ m d : ℝ) :
    actionCoercivityCoeff ℓ m d = min (d ^ ((ℓ - 1) / ℓ)) (d ^ ((m - 1) / m)) := rfl

theorem actionCoercivityFunc_def (ϕ : ℝ → ℝ) (ℓ m s : ℝ) :
    actionCoercivityFunc ϕ ℓ m s =
      min (nFunctionOfDensity ϕ s ^ (1 / ℓ)) (nFunctionOfDensity ϕ s ^ (1 / m)) := rfl

theorem actionCoercivityCoeff_pos {ℓ m d : ℝ} (hd : 0 < d) :
    0 < actionCoercivityCoeff ℓ m d :=
  lt_min (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hd _)

theorem actionCoercivityFunc_nonneg {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ))
    (ℓ m s : ℝ) : 0 ≤ actionCoercivityFunc ϕ ℓ m s :=
  le_min (Real.rpow_nonneg (hΦ.nonneg s) _) (Real.rpow_nonneg (hΦ.nonneg s) _)

theorem actionCoercivityFunc_pos {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {s : ℝ} (hs : s ≠ 0) : 0 < actionCoercivityFunc ϕ ℓ m s :=
  lt_min (Real.rpow_pos_of_pos (hϕ.isNFunction.pos_of_ne_zero hs) _)
    (Real.rpow_pos_of_pos (hϕ.isNFunction.pos_of_ne_zero hs) _)

theorem actionCoercivityFunc_monoOn {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) :
    MonotoneOn (actionCoercivityFunc ϕ ℓ m) (Ici 0) := fun s hs t ht hst ↦ by
  have hΦ := hϕ.isNFunction.strictMonoOn_Ici.monotoneOn hs ht hst
  exact min_le_min
    (Real.rpow_le_rpow (hϕ.isNFunction.nonneg s) hΦ (one_div_nonneg.2 hϕ.left_pos.le))
    (Real.rpow_le_rpow (hϕ.isNFunction.nonneg s) hΦ (one_div_nonneg.2 hϕ.right_pos.le))

private lemma coercivity_lower_le_upper {ℓ m d δ x : ℝ} (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hd : 0 < d) (hδ : 0 < δ) (hx : 0 ≤ x) :
    min (d ^ ((ℓ - 1) / ℓ)) (d ^ ((m - 1) / m)) * min (x ^ (1 / ℓ)) (x ^ (1 / m)) ≤
      (δ / simonenkoUpper ℓ m δ) * x + d * δ := by
  let p : ℝ := if δ ≤ 1 then ℓ else m
  have hp1 : 1 < p := by dsimp [p]; split_ifs <;> linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsim : simonenkoUpper ℓ m δ = δ ^ p := by
    dsimp [p]; split_ifs with h
    · exact simonenkoUpper_of_le_one (zero_lt_one.trans hℓ) hℓm hδ.le h
    · exact simonenkoUpper_of_one_le hℓm (not_le.1 h).le
  rw [hsim]
  let w₁ : ℝ := (p - 1) / p; let w₂ : ℝ := 1 / p
  have hw₁ : 0 < w₁ := div_pos (sub_pos.2 hp1) hp0
  have hw₂ : 0 < w₂ := one_div_pos.2 hp0
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hp0.ne']; ring
  have hw₁_le : w₁ ≤ 1 := by linarith
  have hw₂_le : w₂ ≤ 1 := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
    (div_nonneg (mul_pos hd hδ).le hw₁.le)
    (div_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le (1 - p)) hx) hw₂.le) hw_sum
  have hrhs : w₁ * (d * δ / w₁) + w₂ * (δ ^ (1 - p) * x / w₂) = (δ / δ ^ p) * x + d * δ := by
    have hδp : δ / δ ^ p = δ ^ (1 - p) := by
      rw [Real.rpow_sub hδ, Real.rpow_one]
    rw [mul_div_cancel₀ _ hw₁.ne', mul_div_cancel₀ _ hw₂.ne', hδp]; ring
  have hcoeff1 : 1 ≤ w₁ ^ (-w₁) * w₂ ^ (-w₂) := by
    have h1 : 1 ≤ w₁ ^ (-w₁) := by
      rw [Real.rpow_neg hw₁.le, one_le_inv₀ (Real.rpow_pos_of_pos hw₁ _)]
      exact Real.rpow_le_one hw₁.le hw₁_le hw₁.le
    have h2 : 1 ≤ w₂ ^ (-w₂) := by
      rw [Real.rpow_neg hw₂.le, one_le_inv₀ (Real.rpow_pos_of_pos hw₂ _)]
      exact Real.rpow_le_one hw₂.le hw₂_le hw₂.le
    nlinarith
  have hsplit : (d * δ / w₁) ^ w₁ * (δ ^ (1 - p) * x / w₂) ^ w₂ =
      (w₁ ^ (-w₁) * w₂ ^ (-w₂)) * (d ^ w₁ * x ^ w₂) * (δ ^ w₁ * δ ^ ((1 - p) * w₂)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv,
      Real.mul_rpow (mul_pos hd hδ).le (inv_nonneg.2 hw₁.le),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hδ.le _) hx) (inv_nonneg.2 hw₂.le),
      Real.mul_rpow hd.le hδ.le, Real.mul_rpow (Real.rpow_nonneg hδ.le _) hx,
      ← Real.rpow_mul hδ.le, Real.inv_rpow hw₁.le, Real.inv_rpow hw₂.le,
      ← Real.rpow_neg hw₁.le, ← Real.rpow_neg hw₂.le]
    ring
  have hδ_pow : δ ^ w₁ * δ ^ ((1 - p) * w₂) = 1 := by
    rw [← Real.rpow_add hδ]
    have hexp : w₁ + (1 - p) * w₂ = 0 := by dsimp [w₁, w₂]; field_simp [hp0.ne']; ring
    rw [hexp, Real.rpow_zero]
  have hmin : min (d ^ ((ℓ - 1) / ℓ)) (d ^ ((m - 1) / m)) * min (x ^ (1 / ℓ)) (x ^ (1 / m)) ≤
      d ^ w₁ * x ^ w₂ := by
    refine mul_le_mul ?_ ?_ (le_min (Real.rpow_nonneg hx _) (Real.rpow_nonneg hx _))
      (Real.rpow_nonneg hd.le _)
    · dsimp [p, w₁]; split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
    · dsimp [p, w₂]; split_ifs
      · exact min_le_left _ _
      · exact min_le_right _ _
  calc min (d ^ ((ℓ - 1) / ℓ)) (d ^ ((m - 1) / m)) * min (x ^ (1 / ℓ)) (x ^ (1 / m))
      ≤ d ^ w₁ * x ^ w₂ := hmin
    _ = 1 * (d ^ w₁ * x ^ w₂) * 1 := by ring
    _ ≤ (w₁ ^ (-w₁) * w₂ ^ (-w₂)) * (d ^ w₁ * x ^ w₂) * 1 := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoeff1 (mul_nonneg (Real.rpow_nonneg hd.le _)
            (Real.rpow_nonneg hx _))) zero_le_one
    _ = (w₁ ^ (-w₁) * w₂ ^ (-w₂)) * (d ^ w₁ * x ^ w₂) * (δ ^ w₁ * δ ^ ((1 - p) * w₂)) := by
        rw [hδ_pow]
    _ = (d * δ / w₁) ^ w₁ * (δ ^ (1 - p) * x / w₂) ^ w₂ := hsplit.symm
    _ ≤ (δ / δ ^ p) * x + d * δ := hgm.trans_eq hrhs

/-- Action coercivity on `(σ, τ)` when `V (q t) - c ≥ d > 0` on `(σ, τ)`. -/
theorem actionOn_Ioo_ge_of_sub_potential_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} {c σ τ d : ℝ} {q : ℝ → E} (hq : IsW1PhiCurve ϕ q) (hστ : σ < τ) (hd : 0 < d)
    (hpot : ∀ t ∈ Ioo σ τ, d ≤ V (q t) - c) :
    ENNReal.ofReal
        ((τ - σ) / simonenkoUpper ℓ m (τ - σ) * nFunctionOfDensity ϕ ‖q τ - q σ‖ +
          d * (τ - σ)) ≤
      actionOn ϕ V c (Ioo σ τ) q ∧
    ENNReal.ofReal
        (actionCoercivityCoeff ℓ m d * actionCoercivityFunc ϕ ℓ m ‖q τ - q σ‖) ≤
      actionOn ϕ V c (Ioo σ τ) q := by
  have h12 : actionCoercivityCoeff ℓ m d * actionCoercivityFunc ϕ ℓ m ‖q τ - q σ‖ ≤
      (τ - σ) / simonenkoUpper ℓ m (τ - σ) * nFunctionOfDensity ϕ ‖q τ - q σ‖ + d * (τ - σ) :=
    coercivity_lower_le_upper hϕ.one_lt_left hϕ.le hd (sub_pos.2 hστ)
      (hϕ.isNFunction.nonneg _)
  suffices hmain : ENNReal.ofReal
      ((τ - σ) / simonenkoUpper ℓ m (τ - σ) * nFunctionOfDensity ϕ ‖q τ - q σ‖ +
        d * (τ - σ)) ≤ actionOn ϕ V c (Ioo σ τ) q from
    ⟨hmain, (ENNReal.ofReal_le_ofReal h12).trans hmain⟩
  let J_d : ℝ≥0∞ := ∫⁻ t in Ioo σ τ, ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv q t‖ + d) ∂volume
  have hJd_le : J_d ≤ actionOn ϕ V c (Ioo σ τ) q :=
    setLIntegral_mono' measurableSet_Ioo fun t ht ↦
      ENNReal.ofReal_le_ofReal (add_le_add le_rfl (hpot t ht))
  rcases eq_or_ne J_d ⊤ with htop | hfin_ne
  · rw [htop] at hJd_le; exact le_top.trans hJd_le
  have hfin : J_d < ⊤ := lt_top_iff_ne_top.2 hfin_ne
  have hΦ_am : AEStronglyMeasurable (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖)
      (volume.restrict (Ioo σ τ)) :=
    hϕ.isNFunction.continuous.comp_aestronglyMeasurable
      hq.aestronglyMeasurable_deriv.norm.restrict
  have hΦ_int : IntegrableOn (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖) (Ioo σ τ) volume := by
    refine (lintegral_ofReal_ne_top_iff_integrable hΦ_am
      (Eventually.of_forall fun _ ↦ hϕ.isNFunction.nonneg _)).1 (lt_of_le_of_lt ?_ hfin).ne
    exact lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hd.le)
  have hd_int : IntegrableOn (fun _ : ℝ ↦ d) (Ioo σ τ) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hsum_int : IntegrableOn (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖ + d) (Ioo σ τ) volume :=
    hΦ_int.add hd_int
  have hJd_eq : J_d = ENNReal.ofReal (∫ t in Ioo σ τ, (nFunctionOfDensity ϕ ‖deriv q t‖ + d)
      ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsum_int
      (Eventually.of_forall fun t ↦ add_nonneg (hϕ.isNFunction.nonneg _) hd.le)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hJd_eq ▸ hJd_le)
  have hderiv_int : IntegrableOn (deriv q) (Ioo σ τ) volume := by
    have : Fact (IsNFunction (nFunctionOfDensity ϕ)) := ⟨hϕ.isNFunction⟩
    exact (hq.memW1PhiLoc.memOrlicz_Ioo_right σ τ).integrableOn_Ioo
  have hnorm_le : ‖q τ - q σ‖ ≤ ∫ t in Ioo σ τ, ‖deriv q t‖ ∂volume := by
    rw [← hq.integral_eq_sub σ τ, intervalIntegral.integral_of_le hστ.le,
      integral_Ioc_eq_integral_Ioo]
    exact norm_integral_le_integral_norm _
  let δ := τ - σ
  have hδ : 0 < δ := sub_pos.2 hστ
  have havg_eq : ⨍ t in Ioo σ τ, δ * ‖deriv q t‖ ∂volume = ∫ t in Ioo σ τ, ‖deriv q t‖ ∂volume := by
    have hvol : volume.real (Ioo σ τ) = δ := by simp [Measure.real, hστ.le, δ]
    rw [setAverage_eq, hvol, smul_eq_mul, MeasureTheory.integral_const_mul,
      inv_mul_cancel_left₀ hδ.ne']
  have hJensen := hϕ.isNFunction.convexOn.map_set_average_le
    hϕ.isNFunction.continuous.continuousOn isClosed_univ (μ := volume) (t := Ioo σ τ)
    (by rw [Real.volume_Ioo]; simp [hστ]) measure_Ioo_lt_top.ne
    (Eventually.of_forall fun _ ↦ mem_univ _)
    (hderiv_int.norm.const_mul δ)
    (by
      refine hΦ_int.const_mul (simonenkoUpper ℓ m δ) |>.mono'
        (hϕ.isNFunction.continuous.comp_aestronglyMeasurable
          (hderiv_int.norm.const_mul δ).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
      rw [Function.comp_apply, Real.norm_of_nonneg (hϕ.isNFunction.nonneg _)]
      have hsc := (hϕ.nFunctionOfDensity_mul_scaling_abs ‖deriv q t‖ δ).2
      rw [abs_of_pos hδ, mul_comm ‖deriv q t‖ δ] at hsc
      exact hsc)
  have hΦ_mono := hϕ.isNFunction.strictMonoOn_Ici.monotoneOn (norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
  rw [← havg_eq] at hΦ_mono
  have hΦ_le : nFunctionOfDensity ϕ ‖q τ - q σ‖ ≤
      (simonenkoUpper ℓ m δ / δ) * ∫ t in Ioo σ τ, nFunctionOfDensity ϕ ‖deriv q t‖ ∂volume := by
    refine hΦ_mono.trans (hJensen.trans ?_)
    have hvol : volume.real (Ioo σ τ) = δ := by simp [Measure.real, hστ.le, δ]
    rw [setAverage_eq, hvol, smul_eq_mul, div_eq_mul_inv, mul_comm _ δ⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le)
    calc ∫ t in Ioo σ τ, nFunctionOfDensity ϕ (δ * ‖deriv q t‖) ∂volume
        ≤ ∫ t in Ioo σ τ, simonenkoUpper ℓ m δ * nFunctionOfDensity ϕ ‖deriv q t‖ ∂volume := by
          refine integral_mono ?_ (hΦ_int.const_mul _) fun t ↦ ?_
          · exact (hΦ_int.const_mul (simonenkoUpper ℓ m δ)).mono'
              (hϕ.isNFunction.continuous.comp_aestronglyMeasurable
                (hderiv_int.norm.const_mul δ).aestronglyMeasurable)
              (Eventually.of_forall fun s ↦ by
                rw [Real.norm_of_nonneg (hϕ.isNFunction.nonneg _)]
                have hsc := (hϕ.nFunctionOfDensity_mul_scaling_abs ‖deriv q s‖ δ).2
                rw [abs_of_pos hδ, mul_comm ‖deriv q s‖ δ] at hsc
                exact hsc)
          · have hsc := (hϕ.nFunctionOfDensity_mul_scaling_abs ‖deriv q t‖ δ).2
            rw [abs_of_pos hδ, mul_comm ‖deriv q t‖ δ] at hsc
            exact hsc
      _ = simonenkoUpper ℓ m δ * ∫ t in Ioo σ τ, nFunctionOfDensity ϕ ‖deriv q t‖ ∂volume :=
          MeasureTheory.integral_const_mul _ _
  have hsim_pos : 0 < simonenkoUpper ℓ m δ := by
    rw [simonenkoUpper_def]
    exact (Real.rpow_pos_of_pos hδ ℓ).trans_le (le_max_left _ _)
  have hterm1 : (δ / simonenkoUpper ℓ m δ) * nFunctionOfDensity ϕ ‖q τ - q σ‖ ≤
      ∫ t in Ioo σ τ, nFunctionOfDensity ϕ ‖deriv q t‖ ∂volume := by
    have hmul := mul_le_mul_of_nonneg_left hΦ_le (div_nonneg hδ.le hsim_pos.le)
    rwa [← mul_assoc, div_mul_div_cancel₀ hsim_pos.ne', div_self hδ.ne', one_mul] at hmul
  have hterm2 : ∫ _ in Ioo σ τ, d ∂volume = d * δ := by
    simp [Measure.real, hστ.le, δ, mul_comm]
  rw [integral_add hΦ_int hd_int, hterm2]
  exact add_le_add hterm1 le_rfl

end ActionCoercivity

/-! ### Section 3.1d: Positive and negative witnesses -/

section Witnesses

/-- Negative witness for `IsW1PhiCurve`: a step jump at `0` fails continuity. -/
theorem not_isW1PhiCurve_step (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    ¬ IsW1PhiCurve (fun s ↦ 1 + s ^ 2) (fun t : ℝ ↦ if t ≤ 0 then 0 else e₀) := by
  intro e₀ h
  have ht : Tendsto (fun t : ℝ ↦ if t ≤ 0 then (0 : EuclideanSpace ℝ (Fin d)) else e₀)
      (𝓝[>] 0) (𝓝 e₀) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ ht ↦ by simp [not_le.2 ht])
  have heq :=
    tendsto_nhds_unique (h.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  simp only [le_refl, ↓reduceIte] at heq
  have hn := congrArg norm heq; simp [e₀] at hn

/-- Positive witness for `admissibleSet` and finite positive `actionFun`. -/
theorem admissibleSet_doubleWell_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    let q : ℝ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ if t ≤ 0 then -e₀ else if t ≤ 1 then (1 - t) • (-e₀) + t • e₀ else e₀
    q ∈ admissibleSet (fun s ↦ 1 + s ^ 2) V 0 {-e₀} {e₀} ∧
      0 < actionFun (fun s ↦ 1 + s ^ 2) V 0 q := by
  intro e₀ V q
  have hϕ := isQuasilinearProfile_one_add_sq
  have hseg : IsW1PhiCurve (fun s ↦ 1 + s ^ 2) q := by
    have h1 := ((isW1PhiCurve_segment hϕ (-e₀) e₀).clampRight hϕ 1).clampLeft hϕ 0
    have heq : (fun t ↦ if t ≤ 0 then if (0 : ℝ) ≤ 1 then (1 - 0 : ℝ) • -e₀ + (0 : ℝ) • e₀
        else (1 - 1 : ℝ) • -e₀ + (1 : ℝ) • e₀ else if t ≤ 1 then (1 - t) • -e₀ + t • e₀
        else (1 - 1 : ℝ) • -e₀ + (1 : ℝ) • e₀) = q := by
      ext t; by_cases h0 : t ≤ 0 <;> by_cases h2 : t ≤ 1 <;> simp [q, h0, h2]
    exact heq ▸ h1
  refine ⟨admissibleSet_tendsto ⟨hseg, fun t ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩
      (tendsto_const_nhds.congr' <| (Filter.Eventually.mono (Iic_mem_atBot 0))
        fun t (ht : t ≤ 0) ↦ by simp [q, ht, Metric.infDist_singleton])
      (tendsto_const_nhds.congr' <| (Filter.Eventually.mono (Ioi_mem_atTop 1))
        fun t (ht : 1 < t) ↦ by
          have ht0 : ¬ t ≤ 0 := by linarith
          simp [q, ht0, not_le.2 ht, Metric.infDist_singleton]), ?_⟩
  have hpot : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), (1 / 4 : ℝ) ≤ V (q t) - 0 := fun t ht ↦ by
    have ht0 : ¬ t ≤ 0 := by linarith [ht.1]
    have ht1 : t ≤ 1 := by linarith [ht.2]
    have hqt : q t = (2 * t - 1) • e₀ := by
      simp only [q, ht0, ht1, ↓reduceIte]; module
    have hn : ‖e₀‖ = 1 := by simp [e₀]
    rw [sub_zero, hqt]
    have hm : ‖(2 * t - 1) • e₀ - e₀‖ ^ 2 * ‖(2 * t - 1) • e₀ + e₀‖ ^ 2 =
        (4 * t * (1 - t)) ^ 2 := by
      rw [show (2 * t - 1) • e₀ - e₀ = (2 * t - 2) • e₀ by module,
        show (2 * t - 1) • e₀ + e₀ = (2 * t) • e₀ by module,
        norm_smul, norm_smul, hn, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
        sq_abs, sq_abs]
      ring
    dsimp only [V]
    rw [hm]
    have hb : 1 / 2 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
    nlinarith
  have hcoerc := (actionOn_Ioo_ge_of_sub_potential_ge hϕ hseg (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4) hpot).2
  have hpos : 0 < ENNReal.ofReal
      (actionCoercivityCoeff 2 4 (1 / 4) * actionCoercivityFunc (fun s ↦ 1 + s ^ 2) 2 4
        ‖q (3 / 4) - q (1 / 4)‖) := by
    rw [ENNReal.ofReal_pos]
    refine mul_pos (actionCoercivityCoeff_pos (by norm_num))
      (actionCoercivityFunc_pos hϕ ?_)
    have hdiff : q (3 / 4) - q (1 / 4) = e₀ := by
      simp only [q]; split_ifs <;> try linarith
      module
    rw [hdiff, norm_ne_zero_iff]; intro h0
    have hn := congrArg norm h0; simp [e₀] at hn
  exact hpos.trans_le (hcoerc.trans (actionOn_le_actionFun _ _))

/-- Negative witness for `admissibleSet` and divergence witness for `actionFun`. -/
theorem not_mem_admissibleSet_doubleWell_zero (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - e₀‖ ^ 2 * ‖x + e₀‖ ^ 2
    (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) ∉
        admissibleSet (fun s ↦ 1 + s ^ 2) V 0 {-e₀} {e₀} ∧
      actionFun (fun s ↦ 1 + s ^ 2) V 0 (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) = ⊤ := by
  intro e₀ V
  have hn : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hf := (mem_admissibleSet_iff_frequently.1 h).2.1 (1 / 2) (by norm_num)
    obtain ⟨t, ht⟩ := hf.exists
    rw [Metric.infDist_singleton, dist_zero_left, norm_neg, hn] at ht
    norm_num at ht
  · rw [actionFun_def, actionOn_def, Measure.restrict_univ]
    have hconst : ∀ t : ℝ,
        ENNReal.ofReal (nFunctionOfDensity (fun s ↦ 1 + s ^ 2)
          ‖deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) t‖ + (V 0 - 0)) = 1 := fun t ↦ by
      have hdz : deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin d))) t = 0 :=
        (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin d))).deriv
      rw [hdz, norm_zero, nFunctionOfDensity_zero, zero_add, sub_zero]
      simp [V, hn]
    simp_rw [hconst]; rw [lintegral_const, Real.volume_univ, one_mul]

end Witnesses

end Papers.arxiv_2606_22031
