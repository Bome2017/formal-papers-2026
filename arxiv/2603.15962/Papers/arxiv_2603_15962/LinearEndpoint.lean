module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Papers.arxiv_2603_15962.Defs

import PaperLib.MeasureTheory.Function.Basic
import PaperLib.MeasureTheory.Function.LorentzConvolution
import TauCeti.Analysis.Convolution.Young

/-!
# Aronszajn–Smith Linear Bessel Potential Bounds and `L^p × L^∞` Bilinear Endpoint

Section 6.1 ("`p = ∞` or `q = ∞`") of Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel
Potentials* (`arXiv:2603.15962v1`):

1. **Aronszajn–Smith Theorem 6.1(1) (`L^p → L^p` bound)**:
   for `s > 0` and `1 ≤ p ≤ ∞`, `‖J_s f‖_{L^p} ≤ ‖G_s‖_{L^1} ‖f‖_{L^p} = ‖f‖_{L^p}` via
   upstream `ProbabilityTheory.eLpNorm_besselPotentialOp_le` (`eLpNorm_one_besselKernel`) and
   extended `eLpNorm_eLinearBesselPotential_le`, yielding `memLp_besselPotentialOp`.
2. **Aronszajn–Smith Theorem 6.1(2) (`L^p → L^{r_*, ∞}` and strong `L^{r_*, α}` bounds)**:
   for `0 < s < dim E`, `1 ≤ p` with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`,
   `J_s : L^p(E) → L^{r_*, ∞}(E)` is bounded (via endpoint weak-Lorentz convolution at `p = 1`
   and O'Neil's Lorentz convolution inequality for `1 < p`, which yields the stronger
   `L^{r_*, α}` estimate for all `p ≤ α`).
3. **Lemma 6.2 (`\label{lem:LPLINFTY}`, `L^p × L^∞` and `L^∞ × L^p` endpoints)**:
   combining Theorem 6.1 with pointwise domination `|𝒥_s(f, g)| ≤ ‖g‖_{L^∞} J_s(|f|)` and input
   symmetry yields boundedness of `𝒥_s` on `L^p × L^∞` and `L^∞ × L^p` into both `L^p`
   (`1 ≤ p ≤ ∞`) and `L^{r_*, ∞}` (`1 ≤ p < dim E / s`, plus `L^{r_*, α}` for `1 < p, p ≤ α`).

## Main declarations

* `Papers.arxiv_2603_15962.eLpNorm_eLinearBesselPotential_le`,
  `Papers.arxiv_2603_15962.memLp_besselPotentialOp`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_eLinearBesselPotential_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_besselPotentialOp_le`,
  `Papers.arxiv_2603_15962.memLorentz_besselPotentialOp`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_eLinearBesselPotential_top_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_besselPotentialOp_top_le`,
  `Papers.arxiv_2603_15962.memLorentz_besselPotentialOp_top`.
* `Papers.arxiv_2603_15962.eLpNorm_eBilinearBesselPotential_top_right_le`,
  `Papers.arxiv_2603_15962.eLpNorm_eBilinearBesselPotential_top_left_le`,
  `Papers.arxiv_2603_15962.eLpNorm_bilinearBesselPotential_top_right_le`,
  `Papers.arxiv_2603_15962.eLpNorm_bilinearBesselPotential_top_left_le`,
  `Papers.arxiv_2603_15962.memLp_bilinearBesselPotential_top_right`,
  `Papers.arxiv_2603_15962.memLp_bilinearBesselPotential_top_left`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearBesselPotential_top_right_top_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearBesselPotential_top_left_top_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_top_right_top_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_top_left_top_le`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_top_right_top`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_top_left_top`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_top_right_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_top_left_le`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_top_right`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_top_left`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 6.1, Theorem 6.1 (lines 669–693):
    `ProbabilityTheory.eLpNorm_besselPotentialOp_le` (upstream), `memLp_besselPotentialOp`,
    `exists_eLorentzNorm_besselPotentialOp_top_le`, `exists_eLorentzNorm_besselPotentialOp_le`.
  * Section 6.1, Lemma 6.2 (`\label{lem:LPLINFTY}`, lines 705–721):
    `eLpNorm_bilinearBesselPotential_top_right_le`,
    `eLpNorm_bilinearBesselPotential_top_left_le`,
    `exists_eLorentzNorm_bilinearBesselPotential_top_right_top_le`,
    `exists_eLorentzNorm_bilinearBesselPotential_top_left_top_le`,
    `memLp_bilinearBesselPotential_top_right`, `memLp_bilinearBesselPotential_top_left`,
    `memLorentz_bilinearBesselPotential_top_right_top`,
    `memLorentz_bilinearBesselPotential_top_left_top`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Convolution ENNReal NNReal Real

/-! ### Private Lorentz Monotonicity Helpers -/

private lemma eLorentzNorm_const_mul_ennreal {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (g : α → ℝ≥0∞) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (fun x ↦ c * g x) p q μ = c * eLorentzNorm g p q μ := by
  rw [eLorentzNorm_def, eLorentzNorm_def, ← lorentzRearrFunctional_def,
    ← lorentzRearrFunctional_def]
  simp only [eNorm_eq_self]
  rw [show μ.decreasingRearrangement (fun x ↦ c * g x) =
      fun s ↦ c * μ.decreasingRearrangement g s from
      funext fun s ↦ μ.decreasingRearrangement_const_mul _ _ s,
    lorentzRearrFunctional_const_mul (μ.measurable_decreasingRearrangement _)]

private lemma eLorentzNorm_le_const_mul_of_enorm_le {α F : Type*} [MeasurableSpace α] [ENorm F]
    {f : α → F} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (hpt : ∀ x, ‖f x‖ₑ ≤ c * g x) (p q : ℝ≥0∞)
    (μ : Measure α) :
    eLorentzNorm f p q μ ≤ c * eLorentzNorm g p q μ := by
  rw [← eLorentzNorm_const_mul_ennreal c g p q μ, eLorentzNorm_def, eLorentzNorm_def,
    ← lorentzRearrFunctional_def, ← lorentzRearrFunctional_def]
  exact lorentzRearrFunctional_mono
    (fun s ↦ μ.decreasingRearrangement_mono (fun x ↦ by simpa using hpt x) s) p q

private lemma eLorentzNorm_le_of_enorm_le {α F : Type*} [MeasurableSpace α] [ENorm F]
    {f : α → F} {g : α → ℝ≥0∞} (hpt : ∀ x, ‖f x‖ₑ ≤ g x) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ := by
  simpa using eLorentzNorm_le_const_mul_of_enorm_le (c := 1) (by simpa using hpt) p q μ

private lemma eLpNorm_le_const_mul_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) {c : ℝ≥0∞}
    (hpt : ∀ x, u x ≤ c * v x) (p : ℝ≥0∞) :
    eLpNorm u p μ ≤ c * eLpNorm v p μ := by
  rw [← eLorentzNorm_same_eq_eLpNorm hu.aestronglyMeasurable p,
    ← eLorentzNorm_same_eq_eLpNorm hv.aestronglyMeasurable p]
  exact eLorentzNorm_le_const_mul_of_enorm_le (fun x ↦ by simpa using hpt x) p p μ

section LinearEndpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eLorentzNorm_ofReal_besselKernel_eq {s : ℝ} (hs : 0 < s) (p q : ℝ≥0∞) :
    eLorentzNorm (fun y : E ↦ ENNReal.ofReal (besselKernel s y)) p q volume =
      eLorentzNorm (besselKernel s : E → ℝ) p q volume :=
  (equimeasurableENorm_iff.2 fun _ ↦ by
    congr 1; ext x
    simp only [mem_ofPred_eq, eNorm_eq_self, Real.eNorm_eq_ofReal (besselKernel_nonneg hs x)]
  ).eLorentzNorm_eq p q

/-! ### Section 6.1, Theorem 6.1(1): `L^p → L^p` Boundedness of `J_s` -/

/-- **Aronszajn–Smith Theorem 6.1(1), extended version:** for `s > 0`, `1 ≤ p ≤ ∞`, and
a.e.-measurable `f : E → ℝ≥0∞`, `‖J_s^+ f‖_{L^p} ≤ ‖G_s‖_{L^1} * ‖f‖_{L^p}`. -/
theorem eLpNorm_eLinearBesselPotential_le {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) :
    eLpNorm (eLinearBesselPotential s f) p volume ≤
      eLpNorm (besselKernel s : E → ℝ) 1 volume * eLpNorm f p volume := by
  let K : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (besselKernel s y)
  have hK_meas : AEMeasurable K volume :=
    (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
  have hK_l1 : eLpNorm K 1 volume = eLpNorm (besselKernel s : E → ℝ) 1 volume := by
    rw [eLpNorm_one_eq_lintegral_eNorm hK_meas.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm (integrable_besselKernel hs).aestronglyMeasurable]
    exact lintegral_congr fun y ↦ by
      rw [eNorm_eq_self, Real.eNorm_eq_ofReal (besselKernel_nonneg hs y)]
  rw [show eLinearBesselPotential s f = K ⋆ₗ[volume] f from
    funext (eLinearBesselPotential_eq_lconvolution s f), ← hK_l1]
  exact eLpNorm_lconvolution_le le_rfl hp (by rw [inv_one]) hK_meas hf

/-- **`L^p` membership for Aronszajn–Smith Theorem 6.1(1):** for `s > 0` and `1 ≤ p ≤ ∞`,
`f ∈ L^p(E)` implies `besselPotentialOp s f ∈ L^p(E)`. -/
theorem memLp_besselPotentialOp {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : E → ℝ} (hf : MemLp f p volume) :
    MemLp (besselPotentialOp s f) p volume :=
  memLp_iff.mpr ((eLpNorm_besselPotentialOp_le hs hp hf.aestronglyMeasurable).trans_lt
    (memLp_iff.mp hf))

/-! ### Section 6.1, Theorem 6.1(2): Lorentz Boundedness of `J_s` -/

/-- **Strong Lorentz upgrade of Aronszajn–Smith Theorem 6.1(2), extended version:** for
`0 < s < dim E`, `1 < p`, `s / dim E < 1 / p`, `1 / r_* = 1 / p - s / dim E`, and `p ≤ α`, there
exists `C > 0` such that `‖J_s^+ f‖_{L^{r_*, α}} ≤ ofReal C * ‖f‖_{L^p}`. -/
theorem exists_eLorentzNorm_eLinearBesselPotential_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) (hpα : p ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ≥0∞, AEMeasurable f volume →
      eLorentzNorm (eLinearBesselPotential s f) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hds : 0 < d - s := sub_pos.mpr hsd
  have hsd_pos : 0 < s / d := div_pos hs hd
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hrinv_pos : 0 < (r⁻¹).toReal := by linarith
  have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hrinv_pos
  have hrtop : r ≠ ∞ := fun h ↦ by simp [h] at hrinv_pos
  have hpinv_le1 : (p⁻¹).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp1.le)
  have hrinv_lt1 : (r⁻¹).toReal < 1 := by linarith
  have hr1 : 1 < r := by
    refine ENNReal.inv_lt_one.mp ?_
    rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hrinv_lt1
  set q_K : ℝ≥0∞ := ENNReal.ofReal (d / (d - s))
  have hqK_gt1 : 1 < d / (d - s) := (one_lt_div hds).mpr (by linarith)
  have hqK1 : 1 < q_K := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hqK_gt1
  have hqK0 : q_K ≠ 0 := (zero_lt_one.trans hqK1).ne'
  have hqK_top : q_K ≠ ∞ := ENNReal.ofReal_ne_top
  have hqK_inv : (q_K⁻¹).toReal = 1 - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), inv_div]
    field_simp [hd.ne']
  have hpqr : q_K⁻¹ + p⁻¹ = r⁻¹ + 1 := by
    have h1 : q_K⁻¹ + p⁻¹ ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hqK0, ENNReal.inv_ne_top.mpr hp0⟩
    have h2 : r⁻¹ + 1 ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hr0, ENNReal.one_ne_top⟩
    have hreal : (q_K⁻¹ + p⁻¹).toReal = (r⁻¹ + 1).toReal := by
      rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hqK0) (ENNReal.inv_ne_top.mpr hp0),
        ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hr0) ENNReal.one_ne_top,
        ENNReal.toReal_one, hqK_inv, hpr]
      ring
    rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2, hreal]
  have hα_le : α⁻¹ ≤ ∞⁻¹ + p⁻¹ := by
    rw [ENNReal.inv_top, zero_add]
    exact ENNReal.inv_le_inv.mpr hpα
  obtain ⟨C₀, hC₀_top, hconv⟩ := exists_eLorentzNorm_lconvolution_le (μ := (volume : Measure E))
    hqK1 hp1 hr1 hrtop hpqr ENNReal.top_ne_zero hp0 hα_le
  let K : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (besselKernel s y)
  have hK_meas : AEMeasurable K volume :=
    (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
  have hK_top : eLorentzNorm K q_K ∞ volume ≠ ∞ := by
    rw [eLorentzNorm_ofReal_besselKernel_eq hs q_K ∞]
    exact (memLorentz_iff.mp (memLorentz_besselKernel_weak (E := E) hs hsd)).2.ne
  set M : ℝ≥0∞ := C₀ * eLorentzNorm K q_K ∞ volume
  have hM_top : M ≠ ∞ := ENNReal.mul_ne_top hC₀_top hK_top
  refine ⟨M.toReal + 1, by positivity, fun f hf ↦ ?_⟩
  have hM_le : M ≤ ENNReal.ofReal (M.toReal + 1) := by
    calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM_top).symm
      _ ≤ ENNReal.ofReal (M.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  rw [show eLinearBesselPotential s f = K ⋆ₗ[volume] f from
    funext (eLinearBesselPotential_eq_lconvolution s f)]
  refine (hconv K f hK_meas hf).trans ?_
  rw [eLorentzNorm_same_eq_eLpNorm hf.aestronglyMeasurable p]
  exact mul_le_mul_left hM_le _

/-- **Strong Lorentz upgrade of Aronszajn–Smith Theorem 6.1(2):** for `0 < s < dim E`, `1 < p`,
`s / dim E < 1 / p`, `1 / r_* = 1 / p - s / dim E`, and `p ≤ α`, there exists `C > 0` such that
`‖besselPotentialOp s f‖_{L^{r_*, α}} ≤ ofReal C * ‖f‖_{L^p}`. -/
theorem exists_eLorentzNorm_besselPotentialOp_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) (hpα : p ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, AEStronglyMeasurable f volume →
      eLorentzNorm (besselPotentialOp s f) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eLinearBesselPotential_le (E := E) hs hsd hp1
    hpsd hpr hpα
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  refine (eLorentzNorm_le_of_enorm_le
    (enorm_besselPotentialOp_le_eLinearBesselPotential hs f) r α volume).trans ?_
  exact (hbound _ hf.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf])

/-- **Lorentz membership (`L^{r_*, α}`) for `besselPotentialOp` when `1 < p < dim E / s` and
`p ≤ α`:** `f ∈ L^p(E)` implies `besselPotentialOp s f ∈ L^{r_*, α}(E)`. -/
theorem memLorentz_besselPotentialOp {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) (hpα : p ≤ α)
    {f : E → ℝ} (hf : MemLp f p volume) :
    MemLorentz (besselPotentialOp s f) r α volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_besselPotentialOp_le (E := E) hs hsd hp1
    hpsd hpr hpα
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_besselPotentialOp hs hf.aestronglyMeasurable,
    (hbound f hf.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf)

/-- **Aronszajn–Smith Theorem 6.1(2), extended version:** for `0 < s < dim E`, `1 ≤ p` with
`s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`, there exists `C > 0` such that
`‖J_s^+ f‖_{L^{r_*, ∞}} ≤ ofReal C * ‖f‖_{L^p}` for all a.e.-measurable `f : E → ℝ≥0∞`. -/
theorem exists_eLorentzNorm_eLinearBesselPotential_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ≥0∞, AEMeasurable f volume →
      eLorentzNorm (eLinearBesselPotential s f) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  rcases eq_or_lt_of_le hp1 with hp_eq | hp_gt
  · subst hp_eq
    set d : ℝ := (Module.finrank ℝ E : ℝ)
    have hd : 0 < d := hs.trans hsd
    have hds : 0 < d - s := sub_pos.mpr hsd
    have hrinv_pos : 0 < (r⁻¹).toReal := by linarith
    have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hrinv_pos
    set q_K : ℝ≥0∞ := ENNReal.ofReal (d / (d - s))
    have hqK_gt1 : 1 < d / (d - s) := (one_lt_div hds).mpr (by linarith)
    have hqK1 : 1 < q_K := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hqK_gt1
    have hqK0 : q_K ≠ 0 := (zero_lt_one.trans hqK1).ne'
    have hqK_top : q_K ≠ ∞ := ENNReal.ofReal_ne_top
    have hqK_inv : (q_K⁻¹).toReal = 1 - s / d := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), inv_div]
      field_simp [hd.ne']
    have hr_eq : r = q_K := by
      have hrinv_eq : r⁻¹ = q_K⁻¹ := by
        rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0),
          ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hqK0), hpr, inv_one,
          ENNReal.toReal_one, hqK_inv]
      rw [← inv_inv r, ← inv_inv q_K, hrinv_eq]
    subst hr_eq
    let K : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (besselKernel s y)
    have hK_meas : AEMeasurable K volume :=
      (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
    have hK_top : eLorentzNorm K q_K ∞ volume ≠ ∞ := by
      rw [eLorentzNorm_ofReal_besselKernel_eq hs q_K ∞]
      exact (memLorentz_iff.mp (memLorentz_besselKernel_weak (E := E) hs hsd)).2.ne
    set M : ℝ≥0∞ :=
      ENNReal.ofReal (2 * q_K.toReal / (q_K.toReal - 1)) * eLorentzNorm K q_K ∞ volume
    have hM_top : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_top
    refine ⟨M.toReal + 1, by positivity, fun f hf ↦ ?_⟩
    have hM_le : M ≤ ENNReal.ofReal (M.toReal + 1) := by
      calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM_top).symm
        _ ≤ ENNReal.ofReal (M.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
    rw [show eLinearBesselPotential s f = K ⋆ₗ[volume] f from
      funext (eLinearBesselPotential_eq_lconvolution s f)]
    exact (eLorentzNorm_lconvolution_top_right_le hqK1 hqK_top hK_meas hf).trans
      (mul_le_mul_left hM_le _)
  · exact exists_eLorentzNorm_eLinearBesselPotential_le hs hsd hp_gt hpsd hpr le_top

/-- **Aronszajn–Smith Theorem 6.1(2) (`L^p → L^{r_*, ∞}` bound):** for `0 < s < dim E`, `1 ≤ p`
with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`, there exists `C > 0` such that
`‖besselPotentialOp s f‖_{L^{r_*, ∞}} ≤ ofReal C * ‖f‖_{L^p}` for all a.e. strongly measurable
`f : E → ℝ`. -/
theorem exists_eLorentzNorm_besselPotentialOp_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, AEStronglyMeasurable f volume →
      eLorentzNorm (besselPotentialOp s f) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eLinearBesselPotential_top_le (E := E) hs hsd hp1
    hpsd hpr
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  refine (eLorentzNorm_le_of_enorm_le
    (enorm_besselPotentialOp_le_eLinearBesselPotential hs f) r ∞ volume).trans ?_
  exact (hbound _ hf.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf])

/-- **Weak-Lorentz membership for Aronszajn–Smith Theorem 6.1(2):** for `0 < s < dim E`,
`1 ≤ p` with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`, `f ∈ L^p(E)` implies
`besselPotentialOp s f ∈ L^{r_*, ∞}(E)`. -/
theorem memLorentz_besselPotentialOp_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ))
    {f : E → ℝ} (hf : MemLp f p volume) :
    MemLorentz (besselPotentialOp s f) r ∞ volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_besselPotentialOp_top_le (E := E) hs hsd hp1
    hpsd hpr
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_besselPotentialOp hs hf.aestronglyMeasurable,
    (hbound f hf.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf)

/-! ### Section 6.1, Lemma 6.2: `L^p × L^∞` and `L^∞ × L^p` Endpoints -/

/-- **Lemma 6.2 (`L^p × L^∞ → L^p`, extended version):** for `s > 0` and
`1 ≤ p ≤ ∞`, `‖𝒥_s^+(f, g)‖_{L^p} ≤ ‖G_s‖_{L^1} * ‖f‖_{L^p} * ‖g‖_{L^∞}`. -/
theorem eLpNorm_eBilinearBesselPotential_top_right_le {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    eLpNorm (eBilinearBesselPotential s f g) p volume ≤
      eLpNorm (besselKernel s : E → ℝ) 1 volume * eLpNorm f p volume * eLpNorm g ∞ volume := by
  have h1 := eLpNorm_le_const_mul_of_le (aemeasurable_eBilinearBesselPotential hs hf hg)
    (aemeasurable_eLinearBesselPotential hs hf)
    (eBilinearBesselPotential_le_eLpNorm_top_mul_eLinearBesselPotential hs hf hg) p
  exact (h1.trans (mul_le_mul_right (eLpNorm_eLinearBesselPotential_le hs hp hf) _)).trans_eq
    (by ring)

/-- **Lemma 6.2 (`L^∞ × L^p → L^p`, extended version):** for `s > 0` and
`1 ≤ p ≤ ∞`, `‖𝒥_s^+(f, g)‖_{L^p} ≤ ‖G_s‖_{L^1} * ‖f‖_{L^∞} * ‖g‖_{L^p}`. -/
theorem eLpNorm_eBilinearBesselPotential_top_left_le {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    eLpNorm (eBilinearBesselPotential s f g) p volume ≤
      eLpNorm (besselKernel s : E → ℝ) 1 volume * eLpNorm f ∞ volume * eLpNorm g p volume := by
  rw [show eBilinearBesselPotential s f g = eBilinearBesselPotential s g f from
    funext (eBilinearBesselPotential_swap s f g)]
  exact (eLpNorm_eBilinearBesselPotential_top_right_le hs hp hg hf).trans_eq
    (mul_right_comm _ _ _)

/-- **Lemma 6.2 (`L^p × L^∞ → L^p`):** for `s > 0` and `1 ≤ p ≤ ∞`,
`‖𝒥_s(f, g)‖_{L^p} ≤ ‖G_s‖_{L^1} * ‖f‖_{L^p} * ‖g‖_{L^∞}`. -/
theorem eLpNorm_bilinearBesselPotential_top_right_le {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (bilinearBesselPotential s f g) p volume ≤
      eLpNorm (besselKernel s : E → ℝ) 1 volume * eLpNorm f p volume * eLpNorm g ∞ volume := by
  refine (eLpNorm_mono_eNorm (aestronglyMeasurable_bilinearBesselPotential hs hf hg)
    fun x ↦ ?_).trans ((eLpNorm_eBilinearBesselPotential_top_right_le hs hp hf.eNorm
      hg.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg]))
  simpa only [eNorm_eq_self] using
    enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs f g x

/-- **Lemma 6.2 (`L^∞ × L^p → L^p`):** for `s > 0` and `1 ≤ p ≤ ∞`,
`‖𝒥_s(f, g)‖_{L^p} ≤ ‖G_s‖_{L^1} * ‖f‖_{L^∞} * ‖g‖_{L^p}`. -/
theorem eLpNorm_bilinearBesselPotential_top_left_le {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E → ℝ} (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    eLpNorm (bilinearBesselPotential s f g) p volume ≤
      eLpNorm (besselKernel s : E → ℝ) 1 volume * eLpNorm f ∞ volume * eLpNorm g p volume := by
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact (eLpNorm_bilinearBesselPotential_top_right_le hs hp hg hf).trans_eq
    (mul_right_comm _ _ _)

/-- **`L^p` membership for Lemma 6.2 (`L^p × L^∞ → L^p`):** for `s > 0`
and `1 ≤ p ≤ ∞`, `f ∈ L^p(E)` and `g ∈ L^∞(E)` imply `𝒥_s(f, g) ∈ L^p(E)`. -/
theorem memLp_bilinearBesselPotential_top_right {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g ∞ volume) :
    MemLp (bilinearBesselPotential s f g) p volume := by
  rw [memLp_iff]
  refine (eLpNorm_bilinearBesselPotential_top_right_le hs hp
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_
  rw [eLpNorm_one_besselKernel hs, one_mul]
  exact ENNReal.mul_lt_top (memLp_iff.mp hf) (memLp_iff.mp hg)

/-- **`L^p` membership for Lemma 6.2 (`L^∞ × L^p → L^p`):** for `s > 0`
and `1 ≤ p ≤ ∞`, `f ∈ L^∞(E)` and `g ∈ L^p(E)` imply `𝒥_s(f, g) ∈ L^p(E)`. -/
theorem memLp_bilinearBesselPotential_top_left {s : ℝ} (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E → ℝ} (hf : MemLp f ∞ volume) (hg : MemLp g p volume) :
    MemLp (bilinearBesselPotential s f g) p volume := by
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact memLp_bilinearBesselPotential_top_right hs hp hg hf

/-- **Strong Lorentz upgrade of Lemma 6.2 (`L^p × L^∞ → L^{r_*, α}`):** for `0 < s < dim E`,
`1 < p`, `s / dim E < 1 / p`, `1 / r_* = 1 / p - s / dim E`, and `p ≤ α`, there exists `C > 0`
such that `‖𝒥_s(f, g)‖_{L^{r_*, α}} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^∞}`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_top_right_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) (hpα : p ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g ∞ volume := by
  obtain ⟨C, hC, hlin⟩ := exists_eLorentzNorm_eLinearBesselPotential_le (E := E) hs hsd hp1
    hpsd hpr hpα
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  have hpt : ∀ x, ‖bilinearBesselPotential s f g x‖ₑ ≤
      eLpNorm (fun z ↦ ‖g z‖ₑ) ∞ volume * eLinearBesselPotential s (fun z ↦ ‖f z‖ₑ) x := fun x ↦
    (enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs f g x).trans
      (eBilinearBesselPotential_le_eLpNorm_top_mul_eLinearBesselPotential hs hf.eNorm hg.eNorm x)
  refine ((eLorentzNorm_le_const_mul_of_enorm_le hpt r α volume).trans
    (mul_le_mul_right (hlin _ hf.eNorm) _)).trans_eq ?_
  rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg]; ring

/-- **Strong Lorentz upgrade of Lemma 6.2 (`L^∞ × L^p → L^{r_*, α}`):** for `0 < s < dim E`,
`1 < p`, `s / dim E < 1 / p`, `1 / r_* = 1 / p - s / dim E`, and `p ≤ α`, there exists `C > 0`
such that `‖𝒥_s(f, g)‖_{L^{r_*, α}} ≤ ofReal C * ‖f‖_{L^∞} * ‖g‖_{L^p}`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_top_left_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) (hpα : p ≤ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f ∞ volume * eLpNorm g p volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_right_le (E := E)
    hs hsd hp1 hpsd hpr hpα
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

/-- **Strong Lorentz membership for Lemma 6.2 (`L^p × L^∞ → L^{r_*, α}`):** `f ∈ L^p(E)` and
`g ∈ L^∞(E)` imply `𝒥_s(f, g) ∈ L^{r_*, α}(E)` when `1 < p < dim E / s` and `p ≤ α`. -/
theorem memLorentz_bilinearBesselPotential_top_right {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) (hpα : p ≤ α)
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g ∞ volume) :
    MemLorentz (bilinearBesselPotential s f g) r α volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_right_le (E := E)
    hs hsd hp1 hpsd hpr hpα
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable,
    (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
    (memLp_iff.mp hg)

/-- **Strong Lorentz membership for Lemma 6.2 (`L^∞ × L^p → L^{r_*, α}`):** `f ∈ L^∞(E)` and
`g ∈ L^p(E)` imply `𝒥_s(f, g) ∈ L^{r_*, α}(E)` when `1 < p < dim E / s` and `p ≤ α`. -/
theorem memLorentz_bilinearBesselPotential_top_left {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r α : ℝ≥0∞} (hp1 : 1 < p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) (hpα : p ≤ α)
    {f g : E → ℝ} (hf : MemLp f ∞ volume) (hg : MemLp g p volume) :
    MemLorentz (bilinearBesselPotential s f g) r α volume := by
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact memLorentz_bilinearBesselPotential_top_right hs hsd hp1 hpsd hpr hpα hg hf

/-- **Lemma 6.2 (`L^p × L^∞ → L^{r_*, ∞}`, extended version):** for
`0 < s < dim E`, `1 ≤ p` with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`, there exists
`C > 0` such that `‖𝒥_s^+(f, g)‖_{L^{r_*, ∞}} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^∞}`. -/
theorem exists_eLorentzNorm_eBilinearBesselPotential_top_right_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g ∞ volume := by
  obtain ⟨C, hC, hlin⟩ := exists_eLorentzNorm_eLinearBesselPotential_top_le (E := E) hs hsd hp1
    hpsd hpr
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  have hpt := eBilinearBesselPotential_le_eLpNorm_top_mul_eLinearBesselPotential hs hf hg
  exact ((eLorentzNorm_le_const_mul_of_enorm_le (fun x ↦ by simpa using hpt x) r ∞ volume).trans
    (mul_le_mul_right (hlin f hf) _)).trans_eq (by ring)

/-- **Lemma 6.2 (`L^∞ × L^p → L^{r_*, ∞}`, extended version):** for
`0 < s < dim E`, `1 ≤ p` with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`, there exists
`C > 0` such that `‖𝒥_s^+(f, g)‖_{L^{r_*, ∞}} ≤ ofReal C * ‖f‖_{L^∞} * ‖g‖_{L^p}`. -/
theorem exists_eLorentzNorm_eBilinearBesselPotential_top_left_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f ∞ volume * eLpNorm g p volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eBilinearBesselPotential_top_right_top_le (E := E)
    hs hsd hp1 hpsd hpr
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show eBilinearBesselPotential s f g = eBilinearBesselPotential s g f from
    funext (eBilinearBesselPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

/-- **Lemma 6.2 (`L^p × L^∞ → L^{r_*, ∞}`):** for `0 < s < dim E`,
`1 ≤ p` with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`, there exists `C > 0` such that
`‖𝒥_s(f, g)‖_{L^{r_*, ∞}} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^∞}`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_top_right_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g ∞ volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eBilinearBesselPotential_top_right_top_le (E := E)
    hs hsd hp1 hpsd hpr
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  refine (eLorentzNorm_le_of_enorm_le
    (enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs f g) r ∞ volume).trans ?_
  exact (hbound _ _ hf.eNorm hg.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg])

/-- **Lemma 6.2 (`L^∞ × L^p → L^{r_*, ∞}`):** for `0 < s < dim E`,
`1 ≤ p` with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`, there exists `C > 0` such that
`‖𝒥_s(f, g)‖_{L^{r_*, ∞}} ≤ ofReal C * ‖f‖_{L^∞} * ‖g‖_{L^p}`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_top_left_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f ∞ volume * eLpNorm g p volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_right_top_le (E := E)
    hs hsd hp1 hpsd hpr
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

/-- **Weak-Lorentz membership for Lemma 6.2 (`L^p × L^∞ → L^{r_*, ∞}`):**
for `0 < s < dim E`, `1 ≤ p` with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`,
`f ∈ L^p(E)` and `g ∈ L^∞(E)` imply `𝒥_s(f, g) ∈ L^{r_*, ∞}(E)`. -/
theorem memLorentz_bilinearBesselPotential_top_right_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ))
    {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g ∞ volume) :
    MemLorentz (bilinearBesselPotential s f g) r ∞ volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_top_right_top_le (E := E)
    hs hsd hp1 hpsd hpr
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable,
    (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
    (memLp_iff.mp hg)

/-- **Weak-Lorentz membership for Lemma 6.2 (`L^∞ × L^p → L^{r_*, ∞}`):**
for `0 < s < dim E`, `1 ≤ p` with `s / dim E < 1 / p`, and `1 / r_* = 1 / p - s / dim E`,
`f ∈ L^∞(E)` and `g ∈ L^p(E)` imply `𝒥_s(f, g) ∈ L^{r_*, ∞}(E)`. -/
theorem memLorentz_bilinearBesselPotential_top_left_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hpsd : s / (Module.finrank ℝ E : ℝ) < (p⁻¹).toReal)
    (hpr : (r⁻¹).toReal = (p⁻¹).toReal - s / (Module.finrank ℝ E : ℝ))
    {f g : E → ℝ} (hf : MemLp f ∞ volume) (hg : MemLp g p volume) :
    MemLorentz (bilinearBesselPotential s f g) r ∞ volume := by
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact memLorentz_bilinearBesselPotential_top_right_top hs hsd hp1 hpsd hpr hg hf

end LinearEndpoint

end Papers.arxiv_2603_15962
