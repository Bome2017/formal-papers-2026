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

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2608_02933.Defs

/-!
# Anisotropic Convex Disturbance Bodies, Gauge Intensity, and Support Functions

Anisotropic perturbation geometry and intensity theory for `arXiv:2608.02933` (*From Flows to
Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape*): compact convex disturbance
bodies containing `0` in their interior, Minkowski functional (`gauge`) alignment and ball-sandwich
bounds, continuous-time $C$-admissible controls, $C$-reachable sets, and $C$-intensity with scaling
covariance and Euclidean comparison, support functions $h_C(n)$, and discrete $C$-reachability,
$C$-intensity, sampled $C$-intensity, and the strict/closed gauge first-contact characterization.

## Main declarations

* `Papers.«arxiv-2608.02933».IsDisturbanceBody`, `sInf_nonneg_mem_smul_eq_gauge`,
  `gauge_bounds_of_ball_sandwich`, `IsDisturbanceBody.exists_ball_sandwich`
* `Papers.«arxiv-2608.02933».anisotropicAdmissibleControls`, `anisotropicReachableSet`,
  `anisotropicIntensity`, `anisotropicIntensity_smul`,
  `anisotropicIntensity_bounds_of_ball_sandwich`
* `Papers.«arxiv-2608.02933».supportFun`, `exists_mem_inner_eq_supportFun`,
  `IsDisturbanceBody.inner_le_gauge_mul_supportFun`, `supportFun_closedBall_one`
* `Papers.«arxiv-2608.02933».discreteAnisotropicReachableSet`, `discreteAnisotropicIntensity`,
  `sampledAnisotropicIntensity`, `discreteAnisotropicExitThresholdENNReal_eq_closed`,
  `discreteAnisotropicIntensityENNReal_eq_closedExitThreshold`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`):
  `\label{rem:discrete-first-contact-variants}`, `\label{eq:convex-differential-inclusion}`,
  `\label{def:C-intensity}`, `\label{eq:support-function}`, `\label{prop:C-intensity-comparison}`,
  `\label{eq:C-ball-comparison}`, `\label{rem:anisotropic-sampling-constants}`,
  `\label{subsec:bounded-random-perturbations}`, `\label{eq:finite-exit-characterization}`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Disturbance Bodies and Minkowski Functional (`gauge`) Alignment -/

section DisturbanceBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact convex set `C ⊆ E` with `0 ∈ interior C` is an **anisotropic disturbance body**. -/
def IsDisturbanceBody (C : Set E) : Prop := IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C
theorem isDisturbanceBody_def (C : Set E) :
    IsDisturbanceBody C = (IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C) := rfl
@[simp, grind =] theorem isDisturbanceBody_iff {C : Set E} :
    IsDisturbanceBody C ↔ IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C := Iff.rfl

namespace IsDisturbanceBody
section Accessors
variable {C : Set E}
theorem isCompact (hC : IsDisturbanceBody C) : IsCompact C := hC.1
theorem convex (hC : IsDisturbanceBody C) : Convex ℝ C := hC.2.1
theorem zero_mem_interior (hC : IsDisturbanceBody C) : (0 : E) ∈ interior C := hC.2.2
theorem mem_nhds_zero (hC : IsDisturbanceBody C) : C ∈ 𝓝 (0 : E) :=
  mem_interior_iff_mem_nhds.mp hC.zero_mem_interior
theorem zero_mem (hC : IsDisturbanceBody C) : (0 : E) ∈ C := interior_subset hC.zero_mem_interior
theorem nonempty (hC : IsDisturbanceBody C) : C.Nonempty := ⟨0, hC.zero_mem⟩
theorem absorbent (hC : IsDisturbanceBody C) : Absorbent ℝ C := absorbent_nhds_zero hC.mem_nhds_zero
end Accessors
end IsDisturbanceBody

private lemma smul_closedBall_one_of_pos {r : ℝ} (hr : 0 < r) :
    r • closedBall (0 : E) 1 = closedBall (0 : E) r := by
  rw [smul_closedBall' hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one]

/-- On a proper real normed space, $\overline{B_1(0)}$ is a disturbance body. -/
theorem isDisturbanceBody_closedBall_one [ProperSpace E] :
    IsDisturbanceBody (closedBall (0 : E) 1) :=
  ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩

/-- Positive scalar multiples of a disturbance body remain disturbance bodies. -/
theorem isDisturbanceBody_smul {C : Set E} (hC : IsDisturbanceBody C) {α : ℝ} (hα : 0 < α) :
    IsDisturbanceBody (α • C) :=
  ⟨hC.isCompact.image (continuous_id.const_smul α), hC.convex.smul α,
    (interior_smul₀ hα.ne' C).symm ▸ ⟨0, hC.zero_mem_interior, smul_zero α⟩⟩
alias IsDisturbanceBody.smul := isDisturbanceBody_smul

/-- For `0 ∈ C`, $\inf\{\rho \ge 0 : v \in \rho C\}$ coincides with `gauge C v`. -/
theorem sInf_nonneg_mem_smul_eq_gauge {C : Set E} (hC : (0 : E) ∈ C) (v : E) :
    sInf { ρ : ℝ | 0 ≤ ρ ∧ v ∈ ρ • C } = gauge C v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact (gauge_zero (s := C)).symm ▸ le_antisymm
      (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, 0, hC, zero_smul ℝ (0 : E)⟩)
      (Real.sInf_nonneg fun _ h ↦ h.1)
  · rw [gauge_def]; congr 1; ext ρ; simp only [mem_Ioi, mem_ofPred_eq]
    refine ⟨fun ⟨h0, hmem⟩ ↦ ⟨h0.lt_of_ne' ?_, hmem⟩, fun ⟨hpos, hmem⟩ ↦ ⟨hpos.le, hmem⟩⟩
    rintro rfl; rcases hmem with ⟨c, _, hc⟩; dsimp only at hc; rw [zero_smul] at hc
    exact hv hc.symm

-- The Minkowski functional of `closedBall (0 : E) 1` is the norm.
private lemma gauge_closedBall_one (v : E) :
    gauge (closedBall (0 : E) 1) v = ‖v‖ := by simp [gauge_closedBall zero_le_one]

/-- Norm bounds for `gauge C` under $\rho\,\overline{B_1(0)} \subseteq C \subseteq
R\,\overline{B_1(0)}$ (`0 < ρ ≤ R`). -/
theorem gauge_bounds_of_ball_sandwich {C : Set E} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hρC : ρ • closedBall (0 : E) 1 ⊆ C) (hCR : C ⊆ R • closedBall (0 : E) 1) (v : E) :
    ‖v‖ / R ≤ gauge C v ∧ gauge C v ≤ ‖v‖ / ρ := by
  have hR : 0 < R := hρ.trans_le hρR
  rw [smul_closedBall_one_of_pos hρ] at hρC; rw [smul_closedBall_one_of_pos hR] at hCR
  have habs : Absorbent ℝ (closedBall (0 : E) ρ) :=
    (absorbent_ball_zero (E := E) hρ).mono ball_subset_closedBall
  exact ⟨le_gauge_of_subset_closedBall (habs.mono hρC) hR.le hCR,
    (gauge_mono habs hρC v).trans_eq (gauge_closedBall hρ.le v)⟩

/-- One-sided gauge Lipschitz estimate $\gamma_C(f(x) - f(y)) \le L (R / \rho) \gamma_C(x - y)$. -/
theorem gauge_apply_sub_le_of_lipschitzWith {C : Set E} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hρC : ρ • closedBall (0 : E) 1 ⊆ C) (hCR : C ⊆ R • closedBall (0 : E) 1) {f : E → E}
    {L : ℝ≥0} (hf : LipschitzWith L f) (x y : E) :
    gauge C (f x - f y) ≤ (L : ℝ) * (R / ρ) * gauge C (x - y) := by
  have hfy := (gauge_bounds_of_ball_sandwich hρ hρR hρC hCR (f x - f y)).2
  have hxy := (div_le_iff₀ (hρ.trans_le hρR)).mp
    (gauge_bounds_of_ball_sandwich hρ hρR hρC hCR (x - y)).1
  have hlip : ‖f x - f y‖ ≤ (L : ℝ) * ‖x - y‖ := by simpa [dist_eq_norm] using hf.dist_le_mul x y
  calc gauge C (f x - f y) ≤ ‖f x - f y‖ / ρ := hfy
    _ ≤ ((L : ℝ) * (gauge C (x - y) * R)) / ρ :=
        div_le_div_of_nonneg_right (hlip.trans (mul_le_mul_of_nonneg_left hxy L.coe_nonneg)) hρ.le
    _ = (L : ℝ) * (R / ρ) * gauge C (x - y) := by ring

namespace IsDisturbanceBody
section GaugeProperties
variable {C : Set E}

/-- Every disturbance body is sandwiched between positive multiples of the closed unit ball. -/
theorem exists_ball_sandwich (hC : IsDisturbanceBody C) :
    ∃ ρ R : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ρ • closedBall (0 : E) 1 ⊆ C ∧ C ⊆ R • closedBall (0 : E) 1 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hC.mem_nhds_zero
  obtain ⟨M, hM_sub⟩ := hC.isCompact.isBounded.subset_closedBall (0 : E)
  have hρ : 0 < r / 2 := half_pos hr_pos
  refine ⟨r / 2, max (r / 2) M, hρ, le_max_left _ _, ?_, ?_⟩
  · rw [smul_closedBall_one_of_pos hρ]
    exact (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  · rw [smul_closedBall_one_of_pos (hρ.trans_le (le_max_left _ _))]
    exact hM_sub.trans (closedBall_subset_closedBall (le_max_right _ _))

/-- Continuity, measurability, sublinearity, and sublevels of `gauge C` on a disturbance body. -/
theorem continuous_gauge (hC : IsDisturbanceBody C) : Continuous (gauge C) :=
  _root_.continuous_gauge hC.convex hC.mem_nhds_zero
theorem measurable_gauge_comp {α : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [OpensMeasurableSpace E] (hC : IsDisturbanceBody C) {u : α → E} (hu : Measurable u) :
    Measurable (fun t ↦ gauge C (u t)) := hC.continuous_gauge.measurable.comp hu
theorem aestronglyMeasurable_gauge_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hC : IsDisturbanceBody C) {u : α → E} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t ↦ gauge C (u t)) μ :=
  hC.continuous_gauge.comp_aestronglyMeasurable hu
theorem gauge_add_le (hC : IsDisturbanceBody C) (x y : E) :
    gauge C (x + y) ≤ gauge C x + gauge C y := _root_.gauge_add_le hC.convex hC.absorbent x y
theorem gauge_smul_of_nonneg (_hC : IsDisturbanceBody C) {a : ℝ} (ha : 0 ≤ a) (x : E) :
    gauge C (a • x) = a * gauge C x := by
  simpa [smul_eq_mul] using _root_.gauge_smul_of_nonneg (s := C) ha x
theorem gauge_le_iff (hC : IsDisturbanceBody C) {r : ℝ} (hr : 0 < r) {v : E} :
    gauge C v ≤ r ↔ v ∈ r • C := by
  rw [show (gauge C v ≤ r ↔ gauge C (r⁻¹ • v) ≤ 1) by
    rw [_root_.gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul, inv_mul_le_iff₀ hr,
      mul_one],
    gauge_le_one_iff_mem_closure hC.convex hC.mem_nhds_zero, hC.isCompact.isClosed.closure_eq,
    mem_smul_set_iff_inv_smul_mem₀ hr.ne']
theorem gauge_lt_iff (hC : IsDisturbanceBody C) {r : ℝ} (hr : 0 < r) {v : E} :
    gauge C v < r ↔ v ∈ interior (r • C) := by
  rw [show (gauge C v < r ↔ gauge C (r⁻¹ • v) < 1) by
    rw [_root_.gauge_smul_of_nonneg (inv_nonneg.mpr hr.le), smul_eq_mul, inv_mul_lt_iff₀ hr,
      mul_one],
    gauge_lt_one_iff_mem_interior hC.convex hC.mem_nhds_zero, interior_smul₀ hr.ne',
    mem_smul_set_iff_inv_smul_mem₀ hr.ne']
end GaugeProperties
end IsDisturbanceBody
end DisturbanceBody

/-! ## 2. Continuous Anisotropic Reachable Sets and $C$-Intensity -/

section ContinuousAnisotropicIntensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eLpNorm_top_lt_ofReal_iff {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {g : α → F} {r : ℝ} (hr : 0 < r) : eLpNorm g ⊤ μ < ENNReal.ofReal r ↔
      AEStronglyMeasurable g μ ∧ ∃ r' ∈ Ico 0 r, ∀ᵐ s ∂μ, ‖g s‖ ≤ r' := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hg, r', hr', hle⟩ ↦ (eLpNorm_exponent_top hg).trans_lt
    ((eLpNormEssSup_le_of_ae_bound hle).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hr'.2))⟩
  have hne : eLpNorm g ⊤ μ ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
  have hg := aestronglyMeasurable_of_eLpNorm_ne_top hne
  have htop := eLpNorm_exponent_top hg
  refine ⟨hg, (eLpNorm g ⊤ μ).toReal, ⟨ENNReal.toReal_nonneg, ?_⟩,
    (eNorm_ae_le_eLpNormEssSup g μ).mono fun s hs ↦ by
      simpa [htop, eNorm_eq_nnNorm] using ENNReal.toReal_mono (htop ▸ hne) hs⟩
  rwa [← ENNReal.ofReal_lt_ofReal_iff hr, ENNReal.ofReal_toReal hne]

/-- The class $\mathcal{U}_{r, C}([0, t])$ of **anisotropic admissible controls** on `[0, t]`. -/
def anisotropicAdmissibleControls (C : Set E) (r t : ℝ) : Set (ℝ → E) :=
  if 0 < r then { u | AEStronglyMeasurable u (volume.restrict (Icc 0 t)) ∧
    eLpNorm (fun s ↦ gauge C (u s)) ⊤ (volume.restrict (Icc 0 t)) < ENNReal.ofReal r }
  else if r = 0 then { 0 } else ∅
theorem anisotropicAdmissibleControls_def (C : Set E) (r t : ℝ) :
    anisotropicAdmissibleControls C r t = if 0 < r then
      { u | AEStronglyMeasurable u (volume.restrict (Icc 0 t)) ∧
        eLpNorm (fun s ↦ gauge C (u s)) ⊤ (volume.restrict (Icc 0 t)) < ENNReal.ofReal r }
      else if r = 0 then { 0 } else ∅ := rfl
@[simp, grind =] theorem mem_anisotropicAdmissibleControls_of_pos {C : Set E} {r t : ℝ}
    {u : ℝ → E} (hr : 0 < r) : u ∈ anisotropicAdmissibleControls C r t ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 t)) ∧
        eLpNorm (fun s ↦ gauge C (u s)) ⊤ (volume.restrict (Icc 0 t)) < ENNReal.ofReal r := by
  simp [anisotropicAdmissibleControls, hr]
@[simp, grind =] theorem anisotropicAdmissibleControls_zero (C : Set E) (t : ℝ) :
    anisotropicAdmissibleControls C 0 t = { 0 } := by simp [anisotropicAdmissibleControls]
@[simp, grind =] theorem anisotropicAdmissibleControls_of_neg (C : Set E) {r : ℝ} (hr : r < 0)
    (t : ℝ) : anisotropicAdmissibleControls C r t = ∅ := by
  simp [anisotropicAdmissibleControls, not_lt_of_gt hr, hr.ne]
theorem zero_mem_anisotropicAdmissibleControls (C : Set E) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (0 : ℝ → E) ∈ anisotropicAdmissibleControls C r t := by
  rcases hr.eq_or_lt with rfl | hr_pos; · simp
  exact (mem_anisotropicAdmissibleControls_of_pos hr_pos).mpr
    ⟨aestronglyMeasurable_zero, by simpa using ENNReal.ofReal_pos.mpr hr_pos⟩
theorem anisotropicAdmissibleControls_mono (C : Set E) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (t : ℝ) :
    anisotropicAdmissibleControls C r₁ t ⊆ anisotropicAdmissibleControls C r₂ t := by
  rcases lt_trichotomy r₁ 0 with hneg | rfl | hpos
  · rw [anisotropicAdmissibleControls_of_neg C hneg]; exact empty_subset _
  · rw [anisotropicAdmissibleControls_zero, singleton_subset_iff]
    exact zero_mem_anisotropicAdmissibleControls C hr t
  · exact fun u hu ↦ let ⟨h1, h2⟩ := (mem_anisotropicAdmissibleControls_of_pos hpos).mp hu
      (mem_anisotropicAdmissibleControls_of_pos (hpos.trans_le hr)).mpr
        ⟨h1, h2.trans_le (ENNReal.ofReal_le_ofReal hr)⟩

/-- Unit-ball agreement for `anisotropicAdmissibleControls`. -/
@[simp, grind =] theorem anisotropicAdmissibleControls_closedBall_one (r t : ℝ) :
    anisotropicAdmissibleControls (closedBall (0 : E) 1) r t = admissibleControls r t := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos; · simp [hneg]
  · simp
  · ext u; simp only [mem_anisotropicAdmissibleControls_of_pos hpos,
      mem_admissibleControls_of_pos hpos, gauge_closedBall_one]
    exact and_congr_right fun hu ↦ by rw [eLpNorm_norm u hu]

private lemma anisotropicAdmissibleControls_subset_mul_of_gauge_le {C₁ C₂ : Set E} {c : ℝ}
    (hc : 0 < c) {r t : ℝ}
    (hm : ∀ {u : ℝ → E}, AEStronglyMeasurable u (volume.restrict (Icc 0 t)) →
      AEStronglyMeasurable (fun s ↦ gauge C₁ (u s)) (volume.restrict (Icc 0 t)) →
      AEStronglyMeasurable (fun s ↦ gauge C₂ (u s)) (volume.restrict (Icc 0 t)))
    (hg : ∀ v, gauge C₂ v ≤ c * gauge C₁ v) :
    anisotropicAdmissibleControls C₁ r t ⊆ anisotropicAdmissibleControls C₂ (r * c) t := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [anisotropicAdmissibleControls_of_neg _ hneg]; exact empty_subset _
  · simp
  · intro u hu; rw [mem_anisotropicAdmissibleControls_of_pos hpos,
      eLpNorm_top_lt_ofReal_iff hpos] at hu
    rcases hu with ⟨hu_m, hg_m, b, hb, h_ae⟩
    rw [mem_anisotropicAdmissibleControls_of_pos (mul_pos hpos hc),
      eLpNorm_top_lt_ofReal_iff (mul_pos hpos hc)]
    refine ⟨hu_m, hm hu_m hg_m, b * c, ⟨mul_nonneg hb.1 hc.le, mul_lt_mul_of_pos_right hb.2 hc⟩,
      h_ae.mono fun s hs ↦ ?_⟩
    rw [Real.norm_of_nonneg (gauge_nonneg (s := C₁) _)] at hs
    rw [Real.norm_of_nonneg (gauge_nonneg (s := C₂) _)]
    exact (hg (u s)).trans ((mul_le_mul_of_nonneg_left hs hc.le).trans_eq (mul_comm c b))

theorem admissibleControls_mul_subset_anisotropic {C : Set E} (hC : Convex ℝ C) {ρ : ℝ}
    (hρ : 0 < ρ) (hρC : ρ • closedBall (0 : E) 1 ⊆ C) (r t : ℝ) :
    admissibleControls (r * ρ) t ⊆ anisotropicAdmissibleControls C r t := by
  have hsub : closedBall (0 : E) ρ ⊆ C := smul_closedBall_one_of_pos (E := E) hρ ▸ hρC
  have hcont := continuous_gauge hC (Filter.mem_of_superset (closedBall_mem_nhds 0 hρ) hsub)
  have habs : Absorbent ℝ (closedBall (0 : E) ρ) :=
    (absorbent_ball_zero (E := E) hρ).mono ball_subset_closedBall
  have h := anisotropicAdmissibleControls_subset_mul_of_gauge_le (C₁ := closedBall (0 : E) 1)
    (C₂ := C) (inv_pos.mpr hρ) (r := r * ρ) (t := t)
    (fun hu _ ↦ hcont.comp_aestronglyMeasurable hu) fun v ↦ by
      simpa [gauge_closedBall hρ.le, div_eq_inv_mul] using gauge_mono habs hsub v
  rwa [anisotropicAdmissibleControls_closedBall_one, mul_inv_cancel_right₀ hρ.ne'] at h

theorem anisotropicAdmissibleControls_subset_mul {C : Set E} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hρC : ρ • closedBall (0 : E) 1 ⊆ C) (hCR : C ⊆ R • closedBall (0 : E) 1) (r t : ℝ) :
    anisotropicAdmissibleControls C r t ⊆ admissibleControls (r * R) t := by
  have hR : 0 < R := hρ.trans_le hρR
  simpa only [anisotropicAdmissibleControls_closedBall_one] using
    anisotropicAdmissibleControls_subset_mul_of_gauge_le (C₁ := C) (C₂ := closedBall (0 : E) 1) hR
      (r := r) (t := t) (fun hu _ ↦ by simpa only [gauge_closedBall_one] using hu.norm) fun v ↦ by
        rw [gauge_closedBall_one, mul_comm]
        exact (div_le_iff₀ hR).mp (gauge_bounds_of_ball_sandwich hρ hρR hρC hCR v).1

/-- Every control in `anisotropicAdmissibleControls C r t` (`IsDisturbanceBody C`) is integrable. -/
theorem integrableOn_of_mem_anisotropicAdmissibleControls {C : Set E} (hC : IsDisturbanceBody C)
    {r t : ℝ} {u : ℝ → E} (hu : u ∈ anisotropicAdmissibleControls C r t) :
    IntegrableOn u (Icc 0 t) :=
  let ⟨_, _, hρ, hρR, hρC, hCR⟩ := hC.exists_ball_sandwich
  integrableOn_of_mem_admissibleControls
    (anisotropicAdmissibleControls_subset_mul hρ hρR hρC hCR r t hu)

theorem exists_lt_ae_gauge_le_of_mem_anisotropicAdmissibleControls {C : Set E} {r t : ℝ}
    {u : ℝ → E} (hr : 0 < r) (hu : u ∈ anisotropicAdmissibleControls C r t) :
    ∃ r' ∈ Ico 0 r, ∀ᵐ s ∂volume.restrict (Icc 0 t), gauge C (u s) ≤ r' := by
  rw [mem_anisotropicAdmissibleControls_of_pos hr, eLpNorm_top_lt_ofReal_iff hr] at hu
  rcases hu with ⟨_, _, r', hr', hle⟩
  exact ⟨r', hr', hle.mono fun _ hs ↦ Real.norm_of_nonneg (gauge_nonneg (s := C) _) ▸ hs⟩

theorem ae_gauge_le_of_mem_anisotropicAdmissibleControls {C : Set E} {r t : ℝ} {u : ℝ → E}
    (hr : 0 ≤ r) (hu : u ∈ anisotropicAdmissibleControls C r t) :
    ∀ᵐ s ∂volume.restrict (Icc 0 t), gauge C (u s) ≤ r := by
  rcases hr.eq_or_lt with rfl | hpos
  · rw [anisotropicAdmissibleControls_zero, mem_singleton_iff] at hu; subst hu; simp
  · obtain ⟨r', hr', hle⟩ := exists_lt_ae_gauge_le_of_mem_anisotropicAdmissibleControls hpos hu
    exact hle.mono fun _ hs ↦ hs.trans hr'.2.le

private lemma anisotropicAdmissibleControls_smul_subset {C : Set E} {α : ℝ} (hα : 0 < α)
    (r t : ℝ) : anisotropicAdmissibleControls (α • C) r t ⊆
      anisotropicAdmissibleControls C (r * α) t :=
  anisotropicAdmissibleControls_subset_mul_of_gauge_le hα
    (fun _ hg ↦ (hg.const_smul α).congr (Eventually.of_forall fun s ↦ by
      simp [Pi.smul_apply, gauge_smul_left_of_nonneg hα.le, mul_inv_cancel_left₀ hα.ne']))
    fun v ↦ by simp [gauge_smul_left_of_nonneg hα.le, mul_inv_cancel_left₀ hα.ne']

theorem anisotropicAdmissibleControls_smul {C : Set E} {α : ℝ} (hα : 0 < α) (r t : ℝ) :
    anisotropicAdmissibleControls (α • C) r t = anisotropicAdmissibleControls C (r * α) t := by
  refine Subset.antisymm (anisotropicAdmissibleControls_smul_subset hα r t) ?_
  have hsub := anisotropicAdmissibleControls_smul_subset (C := α • C) (inv_pos.mpr hα) (r * α) t
  rwa [inv_smul_smul₀ hα.ne' C, mul_inv_cancel_right₀ hα.ne' r] at hsub

/-- Exact-time and unrestricted anisotropic reachable sets $\mathcal{R}_{r, C}(S, t)$,
$\mathcal{P}_{r, C}(S)$. -/
def anisotropicExactReachableSet (f : E → E) (C : Set E) (r : ℝ) (S : Set E) (t : ℝ) : Set E :=
  { y | ∃ x₀ ∈ S, ∃ u ∈ anisotropicAdmissibleControls C r t,
    ∃ γ, IsControlledTrajectoryOn f u x₀ t γ ∧ γ t = y }
theorem anisotropicExactReachableSet_def (f : E → E) (C : Set E) (r : ℝ) (S : Set E) (t : ℝ) :
    anisotropicExactReachableSet f C r S t = { y | ∃ x₀ ∈ S,
      ∃ u ∈ anisotropicAdmissibleControls C r t,
        ∃ γ, IsControlledTrajectoryOn f u x₀ t γ ∧ γ t = y } := rfl
@[simp, grind =] theorem mem_anisotropicExactReachableSet_iff {f : E → E} {C S : Set E} {r t : ℝ}
    {y : E} : y ∈ anisotropicExactReachableSet f C r S t ↔
      ∃ x₀ ∈ S, ∃ u ∈ anisotropicAdmissibleControls C r t,
        ∃ γ, IsControlledTrajectoryOn f u x₀ t γ ∧ γ t = y := Iff.rfl
/-- Unrestricted anisotropic reachable set $\mathcal{P}_{r, C}(S)$. -/
def anisotropicReachableSet (f : E → E) (C : Set E) (r : ℝ) (S : Set E) : Set E :=
  ⋃ t ≥ 0, anisotropicExactReachableSet f C r S t
theorem anisotropicReachableSet_def (f : E → E) (C : Set E) (r : ℝ) (S : Set E) :
    anisotropicReachableSet f C r S = ⋃ t ≥ 0, anisotropicExactReachableSet f C r S t := rfl
@[simp, grind =] theorem mem_anisotropicReachableSet_iff {f : E → E} {C S : Set E} {r : ℝ}
    {y : E} :
    y ∈ anisotropicReachableSet f C r S ↔ ∃ t ≥ 0, y ∈ anisotropicExactReachableSet f C r S t := by
  simp [anisotropicReachableSet]
theorem anisotropicReachableSet_mono {f : E → E} {C S₁ S₂ : Set E} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hS : S₁ ⊆ S₂) : anisotropicReachableSet f C r₁ S₁ ⊆ anisotropicReachableSet f C r₂ S₂ :=
  iUnion₂_mono fun t _ _ ⟨x₀, hx₀, u, hu, γ, hγ, hy⟩ ↦
    ⟨x₀, hS hx₀, u, anisotropicAdmissibleControls_mono C hr t hu, γ, hγ, hy⟩

/-- Extended-real **anisotropic continuous-time intensity** $\mu_C(A) \in [0, \infty]$. -/
def anisotropicIntensityENNReal (f : E → E) (C A : Set E) : ℝ≥0∞ :=
  sSup { x | ∃ r ≥ 0, x = ENNReal.ofReal r ∧
    ∃ K, CompactlyContained K (basin f A) ∧ closure (anisotropicReachableSet f C r A) ⊆ K }
theorem anisotropicIntensityENNReal_def (f : E → E) (C A : Set E) :
    anisotropicIntensityENNReal f C A = sSup { x | ∃ r ≥ 0, x = ENNReal.ofReal r ∧
      ∃ K, CompactlyContained K (basin f A) ∧ closure (anisotropicReachableSet f C r A) ⊆ K } := rfl
/-- Real-valued **anisotropic continuous-time intensity** $\mu_C(A)$. -/
def anisotropicIntensity (f : E → E) (C A : Set E) : ℝ :=
  (anisotropicIntensityENNReal f C A).toReal
theorem anisotropicIntensity_def (f : E → E) (C A : Set E) :
    anisotropicIntensity f C A = (anisotropicIntensityENNReal f C A).toReal := rfl
theorem anisotropicIntensity_nonneg (f : E → E) (C A : Set E) :
    0 ≤ anisotropicIntensity f C A := ENNReal.toReal_nonneg

section ContinuousIntensityAPI
variable {f : E → E} {C A : Set E}
theorem ofReal_le_anisotropicIntensityENNReal {r : ℝ} (hr : 0 ≤ r)
    (hadm : ∃ K, CompactlyContained K (basin f A) ∧
      closure (anisotropicReachableSet f C r A) ⊆ K) :
    ENNReal.ofReal r ≤ anisotropicIntensityENNReal f C A := le_sSup ⟨r, hr, rfl, hadm⟩
theorem admissible_of_lt_anisotropicIntensityENNReal {r : ℝ} (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < anisotropicIntensityENNReal f C A) :
    ∃ K, CompactlyContained K (basin f A) ∧ closure (anisotropicReachableSet f C r A) ⊆ K := by
  obtain ⟨_, ⟨r', _, rfl, K, hK, hsub⟩, hrr'⟩ := lt_sSup_iff.mp hlt
  exact ⟨K, hK, (closure_mono (anisotropicReachableSet_mono
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp hrr').le) Subset.rfl)).trans hsub⟩
theorem admissible_of_lt_anisotropicIntensity {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < anisotropicIntensity f C A) :
    ∃ K, CompactlyContained K (basin f A) ∧ closure (anisotropicReachableSet f C r A) ⊆ K := by
  have hne : anisotropicIntensityENNReal f C A ≠ ⊤ := fun htop ↦ by
    rw [anisotropicIntensity_def, htop, ENNReal.toReal_top] at hlt; linarith
  exact admissible_of_lt_anisotropicIntensityENNReal hr
    ((ENNReal.ofReal_lt_iff_lt_toReal hr hne).mpr hlt)
end ContinuousIntensityAPI

@[simp, grind =] theorem anisotropicExactReachableSet_closedBall_one (f : E → E) (r : ℝ)
    (S : Set E) (t : ℝ) : anisotropicExactReachableSet f (closedBall (0 : E) 1) r S t =
      exactReachableSet f r S t := by simp [anisotropicExactReachableSet_def, exactReachableSet_def]
@[simp, grind =] theorem anisotropicReachableSet_closedBall_one (f : E → E) (r : ℝ) (S : Set E) :
    anisotropicReachableSet f (closedBall (0 : E) 1) r S = reachableSet f r S := by
  simp [anisotropicReachableSet_def, reachableSet_def]
@[simp, grind =] theorem anisotropicIntensityENNReal_closedBall_one (f : E → E) (A : Set E) :
    anisotropicIntensityENNReal f (closedBall (0 : E) 1) A = continuousIntensityENNReal f A := by
  simp [anisotropicIntensityENNReal_def, continuousIntensityENNReal_def]
/-- Unit-ball agreement $\mu_{\overline{B_1(0)}}(A) = \mu(A)$. -/
@[simp, grind =] theorem anisotropicIntensity_closedBall_one (f : E → E) (A : Set E) :
    anisotropicIntensity f (closedBall (0 : E) 1) A = continuousIntensity f A := by
  simp [anisotropicIntensity_def, continuousIntensity_def]

/-- Scaling redundancy $\mathcal{P}_{r, \alpha C}(S) = \mathcal{P}_{r \alpha, C}(S)$ (`α > 0`). -/
theorem anisotropicReachableSet_smul {f : E → E} {C : Set E} {α : ℝ} (hα : 0 < α) (r : ℝ)
    (S : Set E) :
    anisotropicReachableSet f (α • C) r S = anisotropicReachableSet f C (r * α) S := by
  simp [anisotropicReachableSet_def, anisotropicExactReachableSet_def,
    anisotropicAdmissibleControls_smul hα]

private lemma anisotropicIntensityENNReal_smul_le {f : E → E} {C : Set E} {α : ℝ} (hα : 0 < α)
    (A : Set E) : anisotropicIntensityENNReal f (α • C) A ≤
      (ENNReal.ofReal α)⁻¹ * anisotropicIntensityENNReal f C A := by
  refine sSup_le fun _ ⟨r, hr, hxr, hadm⟩ ↦ ?_; subst hxr
  rw [anisotropicReachableSet_smul hα] at hadm
  have heq : ENNReal.ofReal r = (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal (r * α) := by
    rw [← ENNReal.ofReal_inv_of_pos hα, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le)]
    congr 1; field_simp [hα.ne']
  have hle := ofReal_le_anisotropicIntensityENNReal (mul_nonneg hr hα.le) hadm
  rw [heq]; gcongr

/-- Scaling covariance $\mu_{\alpha C}(A) = \alpha^{-1} \mu_C(A)$ in `ℝ≥0∞` and `ℝ` (`α > 0`). -/
theorem anisotropicIntensityENNReal_smul {f : E → E} {C : Set E} {α : ℝ} (hα : 0 < α)
    (A : Set E) : anisotropicIntensityENNReal f (α • C) A =
      (ENNReal.ofReal α)⁻¹ * anisotropicIntensityENNReal f C A := by
  refine le_antisymm (anisotropicIntensityENNReal_smul_le hα A) ?_
  have hle := anisotropicIntensityENNReal_smul_le (f := f) (C := α • C) (inv_pos.mpr hα) A
  rw [inv_smul_smul₀ hα.ne' C, ENNReal.ofReal_inv_of_pos hα, inv_inv] at hle
  calc (ENNReal.ofReal α)⁻¹ * anisotropicIntensityENNReal f C A
      ≤ (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * anisotropicIntensityENNReal f (α • C) A) := by
        gcongr
    _ = anisotropicIntensityENNReal f (α • C) A := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hα).ne'
          ENNReal.ofReal_ne_top, one_mul]
theorem anisotropicIntensity_smul {f : E → E} {C : Set E} {α : ℝ} (hα : 0 < α) (A : Set E) :
    anisotropicIntensity f (α • C) A = α⁻¹ * anisotropicIntensity f C A := by
  rw [anisotropicIntensity_def, anisotropicIntensityENNReal_smul hα, ENNReal.toReal_mul,
    ← ENNReal.ofReal_inv_of_pos hα, ENNReal.toReal_ofReal (inv_nonneg.mpr hα.le),
    anisotropicIntensity_def]

/-- Ball-sandwich inclusions $\mathcal{P}_{r\rho}(S) \subseteq \mathcal{P}_{r, C}(S) \subseteq
\mathcal{P}_{r R}(S)$. -/
theorem reachableSet_mul_subset_anisotropicReachableSet {f : E → E} {C : Set E} (hC : Convex ℝ C)
    {ρ : ℝ} (hρ : 0 < ρ) (hρC : ρ • closedBall (0 : E) 1 ⊆ C) (r : ℝ) (S : Set E) :
    reachableSet f (r * ρ) S ⊆ anisotropicReachableSet f C r S :=
  iUnion₂_mono fun t _ _ ⟨x₀, hx₀, u, hu, γ, hγ, hy⟩ ↦
    ⟨x₀, hx₀, u, admissibleControls_mul_subset_anisotropic hC hρ hρC r t hu, γ, hγ, hy⟩
theorem anisotropicReachableSet_subset_reachableSet_mul {f : E → E} {C : Set E} {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρC : ρ • closedBall (0 : E) 1 ⊆ C)
    (hCR : C ⊆ R • closedBall (0 : E) 1) (r : ℝ) (S : Set E) :
    anisotropicReachableSet f C r S ⊆ reachableSet f (r * R) S :=
  iUnion₂_mono fun t _ _ ⟨x₀, hx₀, u, hu, γ, hγ, hy⟩ ↦
    ⟨x₀, hx₀, u, anisotropicAdmissibleControls_subset_mul hρ hρR hρC hCR r t hu, γ, hγ, hy⟩

/-- **Comparison of disturbance geometries** in `ℝ≥0∞`: $\mu(A)/R \le \mu_C(A) \le \mu(A)/\rho$. -/
theorem anisotropicIntensityENNReal_bounds_of_ball_sandwich (f : E → E) {C : Set E}
    (hC : Convex ℝ C) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hρC : ρ • closedBall (0 : E) 1 ⊆ C) (hCR : C ⊆ R • closedBall (0 : E) 1) (A : Set E) :
    continuousIntensityENNReal f A / ENNReal.ofReal R ≤ anisotropicIntensityENNReal f C A ∧
      anisotropicIntensityENNReal f C A ≤ continuousIntensityENNReal f A / ENNReal.ofReal ρ := by
  have hR : 0 < R := hρ.trans_le hρR
  constructor
  · rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hR).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
    refine sSup_le fun _ ⟨u, hu, hxu, K, hK, hsub⟩ ↦ ?_; subst hxu
    have heq : ENNReal.ofReal u = ENNReal.ofReal (u / R) * ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_mul (div_nonneg hu hR.le), div_mul_cancel₀ u hR.ne']
    have hadm := ofReal_le_anisotropicIntensityENNReal (div_nonneg hu hR.le) ⟨K, hK,
      (closure_mono (anisotropicReachableSet_subset_reachableSet_mul hρ hρR hρC hCR
        (u / R) A)).trans (by rwa [div_mul_cancel₀ u hR.ne'])⟩
    rw [heq]; gcongr
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hρ).ne')
      (Or.inl ENNReal.ofReal_ne_top), anisotropicIntensityENNReal_def, ENNReal.sSup_mul]
    refine iSup₂_le fun _ ⟨r, hr, hxr, K, hK, hsub⟩ ↦ ?_; subst hxr; rw [← ENNReal.ofReal_mul hr]
    exact ofReal_le_continuousIntensityENNReal (mul_nonneg hr hρ.le) ⟨K, hK,
      (closure_mono (reachableSet_mul_subset_anisotropicReachableSet hC hρ hρC r A)).trans hsub⟩

/-- **Comparison of disturbance geometries** in `ℝ`: $\mu(A)/R \le \mu_C(A) \le \mu(A)/\rho$. -/
theorem anisotropicIntensity_bounds_of_ball_sandwich (f : E → E) {C : Set E} (hC : Convex ℝ C)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hρC : ρ • closedBall (0 : E) 1 ⊆ C)
    (hCR : C ⊆ R • closedBall (0 : E) 1) (A : Set E) :
    continuousIntensity f A / R ≤ anisotropicIntensity f C A ∧
      anisotropicIntensity f C A ≤ continuousIntensity f A / ρ := by
  have hR : 0 < R := hρ.trans_le hρR
  have hbd := anisotropicIntensityENNReal_bounds_of_ball_sandwich f hC hρ hρR hρC hCR A
  by_cases htop : continuousIntensityENNReal f A = ⊤
  · have htopC : anisotropicIntensityENNReal f C A = ⊤ := top_le_iff.mp <| by
      simpa [htop, ENNReal.top_div_of_lt_top ENNReal.ofReal_lt_top] using hbd.1
    simp [continuousIntensity_def, anisotropicIntensity_def, htop, htopC]
  · have hdiv_ne := ENNReal.div_ne_top htop (ENNReal.ofReal_pos.mpr hρ).ne'
    have hneC : anisotropicIntensityENNReal f C A ≠ ⊤ :=
      fun hc ↦ hdiv_ne (top_le_iff.mp (hc ▸ hbd.2))
    have h1 := ENNReal.toReal_mono hneC hbd.1; have h2 := ENNReal.toReal_mono hdiv_ne hbd.2
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hR.le] at h1
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hρ.le] at h2
    exact ⟨h1, h2⟩
end ContinuousAnisotropicIntensity

/-! ## 3. Support Function of a Disturbance Body -/

section SupportFunction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **support function** $h_C(n) := \sup_{c \in C} \langle n, c \rangle$ of `C : Set E`. -/
def supportFun (C : Set E) (n : E) : ℝ := sSup ((fun c ↦ ⟪n, c⟫_ℝ) '' C)
theorem supportFun_def (C : Set E) (n : E) : supportFun C n = sSup ((fun c ↦ ⟪n, c⟫_ℝ) '' C) := rfl

private lemma continuous_inner_const_left (n : E) : Continuous (fun c : E ↦ ⟪n, c⟫_ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := ‖n‖₊) fun x y ↦ by
    rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
    exact (abs_real_inner_le_norm n (x - y)).trans_eq (by simp)).continuous

/-- Pointwise upper bound and attainment $h_C(n) = \max_{c \in C} \langle n, c \rangle$. -/
theorem inner_le_supportFun {C : Set E} (hC_comp : IsCompact C) {c : E} (hc : c ∈ C) (n : E) :
    ⟪n, c⟫_ℝ ≤ supportFun C n :=
  le_csSup (hC_comp.image (continuous_inner_const_left n)).bddAbove (mem_image_of_mem _ hc)
theorem exists_mem_inner_eq_supportFun {C : Set E} (hC_comp : IsCompact C) (hC_ne : C.Nonempty)
    (n : E) : ∃ c ∈ C, ⟪n, c⟫_ℝ = supportFun C n :=
  (mem_image _ _ _).mp ((hC_comp.image (continuous_inner_const_left n)).sSup_mem (hC_ne.image _))

/-- Sublinearity of `supportFun C`. -/
@[simp, grind =] theorem supportFun_zero_right (C : Set E) : supportFun C 0 = 0 := by
  rcases C.eq_empty_or_nonempty with rfl | hne; · simp [supportFun]
  simp only [supportFun, inner_zero_left]; rw [hne.image_const, csSup_singleton]
theorem supportFun_smul_right (C : Set E) {a : ℝ} (ha : 0 ≤ a) (n : E) :
    supportFun C (a • n) = a * supportFun C n := by
  have himg : ((fun c ↦ ⟪a • n, c⟫_ℝ) '' C) = a • ((fun c ↦ ⟪n, c⟫_ℝ) '' C) := by
    ext x; simp only [mem_image, real_inner_smul_left, mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨⟪n, c⟫_ℝ, ⟨c, hc, rfl⟩, hx⟩, fun ⟨_, ⟨c, hc, rfl⟩, hx⟩ ↦ ⟨c, hc, hx⟩⟩
  rw [supportFun_def, himg, Real.sSup_smul_of_nonneg ha, smul_eq_mul, ← supportFun_def]
theorem supportFun_add_le {C : Set E} (hC_comp : IsCompact C) (hC_ne : C.Nonempty) (n₁ n₂ : E) :
    supportFun C (n₁ + n₂) ≤ supportFun C n₁ + supportFun C n₂ := by
  obtain ⟨c, hc, hc_eq⟩ := exists_mem_inner_eq_supportFun hC_comp hC_ne (n₁ + n₂)
  rw [← hc_eq, inner_add_left]
  exact add_le_add (inner_le_supportFun hC_comp hc n₁) (inner_le_supportFun hC_comp hc n₂)

/-- Polar and gauge duality bounds $\langle n, u \rangle \le r h_C(n)$. -/
theorem inner_le_mul_supportFun_of_mem_smul {C : Set E} (hC_comp : IsCompact C) {r : ℝ}
    (hr : 0 ≤ r) {u : E} (hu : u ∈ r • C) (n : E) : ⟪n, u⟫_ℝ ≤ r * supportFun C n := by
  rcases hu with ⟨c, hc, rfl⟩
  exact (real_inner_smul_right n c r).le.trans
    (mul_le_mul_of_nonneg_left (inner_le_supportFun hC_comp hc n) hr)
theorem IsDisturbanceBody.supportFun_nonneg {C : Set E} (hC : IsDisturbanceBody C) (n : E) :
    0 ≤ supportFun C n := by simpa using inner_le_supportFun hC.isCompact hC.zero_mem n
theorem IsDisturbanceBody.inner_le_gauge_mul_supportFun {C : Set E} (hC : IsDisturbanceBody C)
    (u n : E) : ⟪n, u⟫_ℝ ≤ gauge C u * supportFun C n := by
  rcases (gauge_nonneg (s := C) u).eq_or_lt with h0 | hpos
  · obtain ⟨_, _, hρ, hρR, hρC, hCR⟩ := hC.exists_ball_sandwich
    have hu0 := (div_le_iff₀ (hρ.trans_le hρR)).mp
      ((gauge_bounds_of_ball_sandwich hρ hρR hρC hCR u).1.trans h0.symm.le)
    rw [zero_mul] at hu0; rw [norm_le_zero_iff.mp hu0, inner_zero_right, gauge_zero, zero_mul]
  · exact inner_le_mul_supportFun_of_mem_smul hC.isCompact hpos.le
      ((hC.gauge_le_iff hpos).mp le_rfl) n
theorem IsDisturbanceBody.inner_le_mul_supportFun_of_gauge_le {C : Set E}
    (hC : IsDisturbanceBody C) {r : ℝ} {u : E} (hu : gauge C u ≤ r) (n : E) :
    ⟪n, u⟫_ℝ ≤ r * supportFun C n :=
  (hC.inner_le_gauge_mul_supportFun u n).trans
    (mul_le_mul_of_nonneg_right hu (hC.supportFun_nonneg n))

/-- Support function of the closed unit ball: $h_{\overline{B_1(0)}}(n) = \|n\|$. -/
@[simp, grind =] theorem supportFun_closedBall_one (n : E) :
    supportFun (closedBall (0 : E) 1) n = ‖n‖ := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  refine IsGreatest.csSup_eq ⟨⟨‖n‖⁻¹ • n, ?_, ?_⟩, fun _ ⟨c, hc, hxc⟩ ↦ hxc ▸ ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg n)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · dsimp only; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hn)]
  · exact (real_inner_le_norm n c).trans
      (mul_le_of_le_one_right (norm_nonneg n) (mem_closedBall_zero_iff.mp hc))
end SupportFunction

/-! ## 4. Discrete $C$-Reachability, Discrete $C$-Intensity, and Gauge First-Contact -/

section DiscreteAnisotropicIntensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive **discrete anisotropic exact-step reachable set** $\mathcal{R}_{\rho, C}^F(S, k)$. -/
def discreteAnisotropicExactReachable (F : E → E) (C : Set E) (ρ : ℝ) (S : Set E) : ℕ → Set E
  | 0 => S
  | k + 1 => if 0 < ρ then
      { y | ∃ x ∈ discreteAnisotropicExactReachable F C ρ S k, gauge C (y - F x) < ρ }
    else if ρ = 0 then F '' discreteAnisotropicExactReachable F C ρ S k else ∅
@[simp, grind =] theorem discreteAnisotropicExactReachable_zero (F : E → E) (C : Set E) (ρ : ℝ)
    (S : Set E) : discreteAnisotropicExactReachable F C ρ S 0 = S := rfl
theorem discreteAnisotropicExactReachable_succ_of_pos (F : E → E) (C : Set E) {ρ : ℝ} (hρ : 0 < ρ)
    (S : Set E) (k : ℕ) : discreteAnisotropicExactReachable F C ρ S (k + 1) =
      { y | ∃ x ∈ discreteAnisotropicExactReachable F C ρ S k, gauge C (y - F x) < ρ } := by
  simp [discreteAnisotropicExactReachable, hρ]
@[simp, grind =] theorem discreteAnisotropicExactReachable_succ_zero (F : E → E) (C S : Set E)
    (k : ℕ) : discreteAnisotropicExactReachable F C 0 S (k + 1) =
      F '' discreteAnisotropicExactReachable F C 0 S k := by
  simp [discreteAnisotropicExactReachable]
theorem discreteAnisotropicExactReachable_succ_of_neg (F : E → E) (C : Set E) {ρ : ℝ} (hρ : ρ < 0)
    (S : Set E) (k : ℕ) : discreteAnisotropicExactReachable F C ρ S (k + 1) = ∅ := by
  simp [discreteAnisotropicExactReachable, not_lt_of_gt hρ, hρ.ne]
theorem discreteAnisotropicExactReachable_zero_rho (F : E → E) (C S : Set E) (k : ℕ) :
    discreteAnisotropicExactReachable F C 0 S k = F^[k] '' S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [discreteAnisotropicExactReachable_succ_zero, ih, Function.iterate_succ', image_comp]

theorem discreteAnisotropicExactReachable_mono {F : E → E} {C S₁ S₂ : Set E} {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hS : S₁ ⊆ S₂) (k : ℕ) :
    discreteAnisotropicExactReachable F C ρ₁ S₁ k ⊆
      discreteAnisotropicExactReachable F C ρ₂ S₂ k := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rcases lt_trichotomy ρ₁ 0 with hneg | rfl | hpos
    · rw [discreteAnisotropicExactReachable_succ_of_neg F C hneg]; exact empty_subset _
    · rw [discreteAnisotropicExactReachable_succ_zero]
      rcases hρ.eq_or_lt with rfl | hpos₂
      · rw [discreteAnisotropicExactReachable_succ_zero]; exact image_mono ih
      · rw [discreteAnisotropicExactReachable_succ_of_pos F C hpos₂]
        rintro _ ⟨x, hx, rfl⟩; exact ⟨x, ih hx, by simpa using hpos₂⟩
    · rw [discreteAnisotropicExactReachable_succ_of_pos F C hpos,
        discreteAnisotropicExactReachable_succ_of_pos F C (hpos.trans_le hρ)]
      exact fun _ ⟨x, hx, hlt⟩ ↦ ⟨x, ih hx, hlt.trans_le hρ⟩

/-- Step concatenation and orbit characterization of `discreteAnisotropicExactReachable`. -/
theorem discreteAnisotropicExactReachable_concat (F : E → E) (C : Set E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (S : Set E) (k m : ℕ) :
    discreteAnisotropicExactReachable F C ρ (discreteAnisotropicExactReachable F C ρ S k) m =
      discreteAnisotropicExactReachable F C ρ S (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases hρ.eq_or_lt with rfl | hpos
    · rw [discreteAnisotropicExactReachable_succ_zero, ih, Nat.add_succ,
        discreteAnisotropicExactReachable_succ_zero]
    · rw [discreteAnisotropicExactReachable_succ_of_pos F C hpos, ih, Nat.add_succ,
        discreteAnisotropicExactReachable_succ_of_pos F C hpos]
theorem mem_discreteAnisotropicExactReachable_iff_orbit {F : E → E} {C S : Set E} {ρ : ℝ}
    (hρ : 0 < ρ) {N : ℕ} {y : E} : y ∈ discreteAnisotropicExactReachable F C ρ S N ↔
      ∃ x : ℕ → E, x 0 ∈ S ∧ x N = y ∧ ∀ k < N, gauge C (x (k + 1) - F (x k)) < ρ := by
  induction N generalizing y with
  | zero =>
    simp only [discreteAnisotropicExactReachable_zero, not_lt_zero, IsEmpty.forall_iff,
      implies_true, and_true]
    exact ⟨fun hy ↦ ⟨fun _ ↦ y, hy, rfl⟩, fun ⟨x, hx0, hxy⟩ ↦ hxy ▸ hx0⟩
  | succ N ih =>
    rw [discreteAnisotropicExactReachable_succ_of_pos F C hρ]; simp only [mem_ofPred_eq]
    refine ⟨fun ⟨z, hz, hyz⟩ ↦ ?_, fun ⟨x, hx0, hxN1, hstep⟩ ↦
      ⟨x N, ih.mpr ⟨x, hx0, rfl, fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)⟩,
        hxN1 ▸ hstep N (Nat.lt_succ_self N)⟩⟩
    obtain ⟨x, hx0, hxN, hstep⟩ := ih.mp hz
    refine ⟨fun j ↦ if j ≤ N then x j else y, by simp [hx0], by simp, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · simp only [Nat.succ_le_of_lt hlt, ↓reduceIte, hlt.le]; exact hstep k hlt
    · simp only [Nat.not_succ_le_self, ↓reduceIte, le_rfl, hxN, hyz]

@[simp, grind =] theorem discreteAnisotropicExactReachable_closedBall_one (F : E → E) (ε : ℝ)
    (S : Set E) (k : ℕ) : discreteAnisotropicExactReachable F (closedBall (0 : E) 1) ε S k =
      discreteExactReachable F ε S k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases lt_trichotomy ε 0 with hneg | rfl | hpos
    · rw [discreteAnisotropicExactReachable_succ_of_neg F _ hneg,
        discreteExactReachable_succ_of_neg F hneg]
    · simp [ih]
    · rw [discreteAnisotropicExactReachable_succ_of_pos F _ hpos,
        discreteExactReachable_succ_of_pos F hpos, ih]; ext y; simp [mem_ball, dist_eq_norm]

/-- Unrestricted **discrete anisotropic reachable set** $\mathcal{P}_{\rho, C}^F(S)$. -/
def discreteAnisotropicReachableSet (F : E → E) (C : Set E) (ρ : ℝ) (S : Set E) : Set E :=
  ⋃ k : ℕ, discreteAnisotropicExactReachable F C ρ S k
theorem discreteAnisotropicReachableSet_def (F : E → E) (C : Set E) (ρ : ℝ) (S : Set E) :
    discreteAnisotropicReachableSet F C ρ S =
      ⋃ k : ℕ, discreteAnisotropicExactReachable F C ρ S k := rfl
@[simp, grind =] theorem mem_discreteAnisotropicReachableSet_iff {F : E → E} {C S : Set E} {ρ : ℝ}
    {y : E} : y ∈ discreteAnisotropicReachableSet F C ρ S ↔
      ∃ k : ℕ, y ∈ discreteAnisotropicExactReachable F C ρ S k := mem_iUnion
theorem subset_discreteAnisotropicReachableSet (F : E → E) (C : Set E) (ρ : ℝ) (S : Set E) :
    S ⊆ discreteAnisotropicReachableSet F C ρ S := fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩
theorem discreteAnisotropicReachableSet_mono {F : E → E} {C S₁ S₂ : Set E} {ρ₁ ρ₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hS : S₁ ⊆ S₂) :
    discreteAnisotropicReachableSet F C ρ₁ S₁ ⊆ discreteAnisotropicReachableSet F C ρ₂ S₂ :=
  iUnion_mono fun k ↦ discreteAnisotropicExactReachable_mono hρ hS k
@[simp, grind =] theorem discreteAnisotropicReachableSet_closedBall_one (F : E → E) (ε : ℝ)
    (S : Set E) : discreteAnisotropicReachableSet F (closedBall (0 : E) 1) ε S =
      discreteReachableSet F ε S := by
  simp [discreteAnisotropicReachableSet_def, discreteReachableSet_def]

/-- Extended-real and real **discrete anisotropic intensity** $\mu_{F, C}(A)$. -/
def discreteAnisotropicIntensityENNReal (F : E → E) (C A : Set E) : ℝ≥0∞ :=
  sSup { x | ∃ ρ ≥ 0, x = ENNReal.ofReal ρ ∧
    ∃ K, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteAnisotropicReachableSet F C ρ A) ⊆ K }
theorem discreteAnisotropicIntensityENNReal_def (F : E → E) (C A : Set E) :
    discreteAnisotropicIntensityENNReal F C A = sSup { x | ∃ ρ ≥ 0, x = ENNReal.ofReal ρ ∧
      ∃ K, CompactlyContained K (discreteBasin F A) ∧
        closure (discreteAnisotropicReachableSet F C ρ A) ⊆ K } := rfl
/-- Real-valued **discrete anisotropic intensity** $\mu_{F, C}(A)$. -/
def discreteAnisotropicIntensity (F : E → E) (C A : Set E) : ℝ :=
  (discreteAnisotropicIntensityENNReal F C A).toReal
theorem discreteAnisotropicIntensity_def (F : E → E) (C A : Set E) :
    discreteAnisotropicIntensity F C A = (discreteAnisotropicIntensityENNReal F C A).toReal := rfl
theorem discreteAnisotropicIntensity_nonneg (F : E → E) (C A : Set E) :
    0 ≤ discreteAnisotropicIntensity F C A := ENNReal.toReal_nonneg

section DiscreteIntensityAPI
variable {F : E → E} {C A : Set E}
theorem ofReal_le_discreteAnisotropicIntensityENNReal {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hadm : ∃ K, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteAnisotropicReachableSet F C ρ A) ⊆ K) :
    ENNReal.ofReal ρ ≤ discreteAnisotropicIntensityENNReal F C A := le_sSup ⟨ρ, hρ, rfl, hadm⟩
theorem admissible_of_lt_discreteAnisotropicIntensityENNReal {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlt : ENNReal.ofReal ρ < discreteAnisotropicIntensityENNReal F C A) :
    ∃ K, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteAnisotropicReachableSet F C ρ A) ⊆ K := by
  obtain ⟨_, ⟨ρ', _, rfl, K, hK, hsub⟩, hlt'⟩ := lt_sSup_iff.mp hlt
  exact ⟨K, hK, (closure_mono (discreteAnisotropicReachableSet_mono
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ).mp hlt').le) Subset.rfl)).trans hsub⟩
theorem admissible_of_lt_discreteAnisotropicIntensity {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlt : ρ < discreteAnisotropicIntensity F C A) :
    ∃ K, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteAnisotropicReachableSet F C ρ A) ⊆ K := by
  have hne : discreteAnisotropicIntensityENNReal F C A ≠ ⊤ := fun htop ↦ by
    rw [discreteAnisotropicIntensity_def, htop, ENNReal.toReal_top] at hlt; linarith
  exact admissible_of_lt_discreteAnisotropicIntensityENNReal hρ
    ((ENNReal.ofReal_lt_iff_lt_toReal hρ hne).mpr hlt)
end DiscreteIntensityAPI

@[simp, grind =] theorem discreteAnisotropicIntensityENNReal_closedBall_one (F : E → E)
    (A : Set E) : discreteAnisotropicIntensityENNReal F (closedBall (0 : E) 1) A =
      discreteIntensityENNReal F A := by
  simp [discreteAnisotropicIntensityENNReal_def, discreteIntensityENNReal_def]
@[simp, grind =] theorem discreteAnisotropicIntensity_closedBall_one (F : E → E) (A : Set E) :
    discreteAnisotropicIntensity F (closedBall (0 : E) 1) A = discreteIntensity F A := by
  simp [discreteAnisotropicIntensity_def, discreteIntensity_def]

/-- Extended-real **sampled discrete anisotropic intensity** $\mu_{h, C}(A) \in [0, \infty]$. -/
def sampledAnisotropicIntensityENNReal (f : E → E) (h : ℝ) (C A : Set E) : ℝ≥0∞ :=
  discreteAnisotropicIntensityENNReal (forwardFlow f h) C A
theorem sampledAnisotropicIntensityENNReal_def (f : E → E) (h : ℝ) (C A : Set E) :
    sampledAnisotropicIntensityENNReal f h C A =
      discreteAnisotropicIntensityENNReal (forwardFlow f h) C A := rfl
/-- Real-valued **sampled discrete anisotropic intensity** $\mu_{h, C}(A)$. -/
def sampledAnisotropicIntensity (f : E → E) (h : ℝ) (C A : Set E) : ℝ :=
  discreteAnisotropicIntensity (forwardFlow f h) C A
theorem sampledAnisotropicIntensity_def (f : E → E) (h : ℝ) (C A : Set E) :
    sampledAnisotropicIntensity f h C A = discreteAnisotropicIntensity (forwardFlow f h) C A := rfl
@[simp, grind =] theorem sampledAnisotropicIntensityENNReal_closedBall_one (f : E → E) (h : ℝ)
    (A : Set E) : sampledAnisotropicIntensityENNReal f h (closedBall (0 : E) 1) A =
      sampledIntensityENNReal f h A := by
  simp [sampledAnisotropicIntensityENNReal_def, sampledIntensityENNReal_def]
@[simp, grind =] theorem sampledAnisotropicIntensity_closedBall_one (f : E → E) (h : ℝ)
    (A : Set E) : sampledAnisotropicIntensity f h (closedBall (0 : E) 1) A =
      sampledIntensity f h A := by simp [sampledAnisotropicIntensity_def, sampledIntensity_def]

/-- Extended-real strict gauge **discrete exit threshold** (`gauge C e < ρ`). -/
def discreteAnisotropicExitThresholdENNReal (F : E → E) (C A : Set E) : ℝ≥0∞ :=
  sInf { x | ∃ ρ > 0, x = ENNReal.ofReal ρ ∧ ∃ N ≥ 1, ∃ x_seq : ℕ → E, x_seq 0 ∈ A ∧
    (∀ k < N, gauge C (x_seq (k + 1) - F (x_seq k)) < ρ) ∧ x_seq N ∉ discreteBasin F A }
theorem discreteAnisotropicExitThresholdENNReal_def (F : E → E) (C A : Set E) :
    discreteAnisotropicExitThresholdENNReal F C A = sInf { x | ∃ ρ > 0, x = ENNReal.ofReal ρ ∧
      ∃ N ≥ 1, ∃ x_seq : ℕ → E, x_seq 0 ∈ A ∧
        (∀ k < N, gauge C (x_seq (k + 1) - F (x_seq k)) < ρ) ∧ x_seq N ∉ discreteBasin F A } := rfl
/-- Real-valued strict gauge **discrete exit threshold**. -/
def discreteAnisotropicExitThreshold (F : E → E) (C A : Set E) : ℝ :=
  (discreteAnisotropicExitThresholdENNReal F C A).toReal
theorem discreteAnisotropicExitThreshold_def (F : E → E) (C A : Set E) :
    discreteAnisotropicExitThreshold F C A =
      (discreteAnisotropicExitThresholdENNReal F C A).toReal := rfl
/-- Extended-real closed-kick **discrete exit threshold** (`e ∈ ρ • C`). -/
def discreteClosedExitThresholdENNReal (F : E → E) (C A : Set E) : ℝ≥0∞ :=
  sInf { x | ∃ ρ > 0, x = ENNReal.ofReal ρ ∧ ∃ N ≥ 1, ∃ x_seq : ℕ → E, x_seq 0 ∈ A ∧
    (∀ k < N, x_seq (k + 1) - F (x_seq k) ∈ ρ • C) ∧ x_seq N ∉ discreteBasin F A }
theorem discreteClosedExitThresholdENNReal_def (F : E → E) (C A : Set E) :
    discreteClosedExitThresholdENNReal F C A = sInf { x | ∃ ρ > 0, x = ENNReal.ofReal ρ ∧
      ∃ N ≥ 1, ∃ x_seq : ℕ → E, x_seq 0 ∈ A ∧
        (∀ k < N, x_seq (k + 1) - F (x_seq k) ∈ ρ • C) ∧ x_seq N ∉ discreteBasin F A } := rfl
/-- Real-valued closed-kick **discrete exit threshold**. -/
def discreteClosedExitThreshold (F : E → E) (C A : Set E) : ℝ :=
  (discreteClosedExitThresholdENNReal F C A).toReal
theorem discreteClosedExitThreshold_def (F : E → E) (C A : Set E) :
    discreteClosedExitThreshold F C A = (discreteClosedExitThresholdENNReal F C A).toReal := rfl

theorem discreteAnisotropicExitThresholdENNReal_eq_sInf_sdiff {F : E → E} {C A : Set E}
    (hAB : A ⊆ discreteBasin F A) : discreteAnisotropicExitThresholdENNReal F C A =
      sInf { x | ∃ ρ > 0, x = ENNReal.ofReal ρ ∧
        (discreteAnisotropicReachableSet F C ρ A \ discreteBasin F A).Nonempty } := by
  rw [discreteAnisotropicExitThresholdENNReal_def]; congr 1; ext x
  refine exists_congr fun ρ ↦ and_congr_right fun hρ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨N, _, x_seq, hx0, hstep, hxN⟩ ↦ ⟨x_seq N, mem_iUnion.mpr ⟨N,
      (mem_discreteAnisotropicExactReachable_iff_orbit hρ).mpr ⟨x_seq, hx0, rfl, hstep⟩⟩, hxN⟩,
     fun ⟨y, hyR, hyB⟩ ↦ ?_⟩
  obtain ⟨N, hyN⟩ := mem_iUnion.mp hyR
  obtain ⟨x_seq, hx0, rfl, hstep⟩ := (mem_discreteAnisotropicExactReachable_iff_orbit hρ).mp hyN
  exact ⟨N, Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hyB (h0 ▸ hAB hx0), x_seq, hx0, hstep, hyB⟩

/-- **Equivalence of strict and closed discrete exit thresholds** for a disturbance body `C`. -/
theorem discreteAnisotropicExitThresholdENNReal_eq_closed (F : E → E) {C : Set E}
    (hC : IsDisturbanceBody C) (A : Set E) :
    discreteAnisotropicExitThresholdENNReal F C A = discreteClosedExitThresholdENNReal F C A := by
  refine le_antisymm (le_sInf ?_) (sInf_le_sInf fun _ ⟨ρ, hρ, hx, N, hN, x_seq, hx0, hlt, hxN⟩ ↦
    ⟨ρ, hρ, hx, N, hN, x_seq, hx0, fun k hk ↦ (hC.gauge_le_iff hρ).mp (hlt k hk).le, hxN⟩)
  rintro _ ⟨ρ, hρ, rfl, N, hN, x_seq, hx0, hmem, hxN⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_r : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  rw [show ENNReal.ofReal ρ + (ε : ℝ≥0∞) = ENNReal.ofReal (ρ + (ε : ℝ)) by
    rw [ENNReal.ofReal_add hρ.le hε_r.le, ENNReal.ofReal_coe_nnreal]]
  exact sInf_le ⟨ρ + (ε : ℝ), add_pos hρ hε_r, rfl, N, hN, x_seq, hx0,
    fun k hk ↦ (gauge_le_of_mem hρ.le (hmem k hk)).trans_lt (lt_add_of_pos_right ρ hε_r), hxN⟩
theorem discreteAnisotropicExitThreshold_eq_closed (F : E → E) {C : Set E}
    (hC : IsDisturbanceBody C) (A : Set E) :
    discreteAnisotropicExitThreshold F C A = discreteClosedExitThreshold F C A := by
  rw [discreteAnisotropicExitThreshold_def, discreteClosedExitThreshold_def,
    discreteAnisotropicExitThresholdENNReal_eq_closed F hC A]

private lemma exists_gt_ofReal_lt_ennreal {ρ : ℝ} (hρ : 0 ≤ ρ) {T : ℝ≥0∞}
    (hlt : ENNReal.ofReal ρ < T) : ∃ ρ' : ℝ, ρ < ρ' ∧ ENNReal.ofReal ρ' < T := by
  rcases eq_or_ne T ⊤ with rfl | hne; · exact ⟨ρ + 1, lt_add_one ρ, ENNReal.ofReal_lt_top⟩
  have hρL : ρ < T.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hρ hne).mp hlt
  exact ⟨(ρ + T.toReal) / 2, by linarith,
    (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hne).mpr (by linarith)⟩

/-- Subcritical closure containment $\overline{\mathcal{P}_{\rho, C}^F(A)} \subseteq
\mathcal{D}_F(A)$ below `discreteAnisotropicExitThresholdENNReal F C A`. -/
theorem closure_discreteAnisotropicReachableSet_subset_discreteBasin {F : E → E} {C A : Set E}
    (hC : IsDisturbanceBody C) (hA : IsDiscreteAttractor F A) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hlt : ENNReal.ofReal ρ < discreteAnisotropicExitThresholdENNReal F C A) :
    closure (discreteAnisotropicReachableSet F C ρ A) ⊆ discreteBasin F A := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · have h0_eq : discreteAnisotropicReachableSet F C 0 A = A := by
      ext y; simp [discreteAnisotropicExactReachable_zero_rho, hA.iterate_image_eq]
    rw [h0_eq, hA.isCompact.isClosed.closure_eq]; exact hA.subset_discreteBasin
  · obtain ⟨ρ', hρρ', hlt'⟩ := exists_gt_ofReal_lt_ennreal hρ_pos.le hlt
    have hρ'_pos : 0 < ρ' := hρ_pos.trans hρρ'
    have hsub_basin : discreteAnisotropicReachableSet F C ρ' A ⊆ discreteBasin F A :=
      fun y hy ↦ by_contra fun hyB ↦ not_lt_of_ge
        (discreteAnisotropicExitThresholdENNReal_eq_sInf_sdiff hA.subset_discreteBasin ▸
          sInf_le ⟨ρ', hρ'_pos, rfl, y, hy, hyB⟩) hlt'
    obtain ⟨δ, hδ_pos, hδ_gauge⟩ := Metric.tendsto_nhds_nhds.mp
      (tendsto_gauge_nhds_zero hC.mem_nhds_zero) (ρ' - ρ) (sub_pos.mpr hρρ')
    intro z hz; by_cases hzA : z ∈ A; · exact hA.subset_discreteBasin hzA
    obtain ⟨y, ⟨hy_ball, hy_notA⟩, hy_reach⟩ := mem_closure_iff.mp hz (ball z δ ∩ Aᶜ)
      (isOpen_ball.inter hA.isCompact.isClosed.isOpen_compl) ⟨mem_ball_self hδ_pos, hzA⟩
    obtain ⟨N, hyN⟩ := mem_iUnion.mp hy_reach
    rcases N with _ | M; · exact (hy_notA hyN).elim
    obtain ⟨x_prev, hx_prev, hy_kick⟩ :=
      (discreteAnisotropicExactReachable_succ_of_pos F C hρ_pos A M).subset hyN
    have hgauge_zy : gauge C (z - y) < ρ' - ρ := by
      simpa [Real.dist_eq, abs_of_nonneg (gauge_nonneg _)] using hδ_gauge
        (by simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hy_ball)
    have hkick_z : gauge C (z - F x_prev) < ρ' :=
      calc gauge C (z - F x_prev) = gauge C ((y - F x_prev) + (z - y)) := by abel_nf
        _ ≤ gauge C (y - F x_prev) + gauge C (z - y) := hC.gauge_add_le _ _
        _ < ρ + (ρ' - ρ) := add_lt_add hy_kick hgauge_zy
        _ = ρ' := add_sub_cancel _ _
    refine hsub_basin (mem_iUnion.mpr ⟨M + 1, ?_⟩)
    rw [discreteAnisotropicExactReachable_succ_of_pos F C hρ'_pos]
    exact ⟨x_prev, discreteAnisotropicExactReachable_mono hρρ'.le Subset.rfl M hx_prev, hkick_z⟩

section FirstContactCharacterization
variable {F : E → E} {C A : Set E}

/-- **Anisotropic discrete first-contact characterization** in `ℝ≥0∞` (strict gauge threshold). -/
theorem discreteAnisotropicIntensityENNReal_eq_exitThreshold (hC : IsDisturbanceBody C)
    (hF : Continuous F) (hA : IsDiscreteAttractor F A)
    (hconf : ∃ Q : Set E, IsCompact Q ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ENNReal.ofReal ρ < discreteAnisotropicExitThresholdENNReal F C A →
      closure (discreteAnisotropicReachableSet F C ρ A) ⊆ Q) :
    discreteAnisotropicIntensityENNReal F C A = discreteAnisotropicExitThresholdENNReal F C A := by
  obtain ⟨Q, hQ, hsubQ⟩ := hconf; apply le_antisymm
  · refine sSup_le fun _ ⟨ρ, hρ, hxρ, K, hK, hsubK⟩ ↦ ?_; subst hxρ
    rw [discreteAnisotropicExitThresholdENNReal_eq_sInf_sdiff hA.subset_discreteBasin]
    refine le_sInf fun _ ⟨ρ', hρ', hxρ', y, hyR, hyB⟩ ↦ ?_; subst hxρ'
    by_contra! hlt
    exact hyB (hK.subset (hsubK (subset_closure (discreteAnisotropicReachableSet_mono
      (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ'.le).mp hlt).le) Subset.rfl hyR))))
  · by_contra! hlt
    have hne : discreteAnisotropicIntensityENNReal F C A ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨ρ', hlt_r₀, hρ'_lt⟩ := exists_gt_ofReal_lt_ennreal ENNReal.toReal_nonneg
      (by rwa [ENNReal.ofReal_toReal hne])
    have hρ'_nn : 0 ≤ ρ' := ENNReal.toReal_nonneg.trans hlt_r₀.le
    have hsubB := closure_discreteAnisotropicReachableSet_subset_discreteBasin hC hA hρ'_nn hρ'_lt
    have hcomp := hQ.of_isClosed_subset isClosed_closure (hsubQ ρ' hρ'_nn hρ'_lt)
    have hle := ofReal_le_discreteAnisotropicIntensityENNReal hρ'_nn ⟨_,
      (compactlyContained_of_isOpen (hA.isOpen_discreteBasin hF)).mpr ⟨hcomp, hsubB⟩, Subset.rfl⟩
    exact not_lt_of_ge ((ENNReal.ofReal_le_iff_le_toReal hne).mp hle) hlt_r₀

/-- **Anisotropic discrete first-contact characterization** in `ℝ≥0∞` and `ℝ` (closed `ρ • C`). -/
theorem discreteAnisotropicIntensityENNReal_eq_closedExitThreshold (hC : IsDisturbanceBody C)
    (hF : Continuous F) (hA : IsDiscreteAttractor F A)
    (hconf : ∃ Q : Set E, IsCompact Q ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ENNReal.ofReal ρ < discreteAnisotropicExitThresholdENNReal F C A →
      closure (discreteAnisotropicReachableSet F C ρ A) ⊆ Q) :
    discreteAnisotropicIntensityENNReal F C A = discreteClosedExitThresholdENNReal F C A :=
  (discreteAnisotropicIntensityENNReal_eq_exitThreshold hC hF hA hconf).trans
    (discreteAnisotropicExitThresholdENNReal_eq_closed F hC A)
theorem discreteAnisotropicIntensity_eq_closedExitThreshold (hC : IsDisturbanceBody C)
    (hF : Continuous F) (hA : IsDiscreteAttractor F A)
    (hconf : ∃ Q : Set E, IsCompact Q ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ENNReal.ofReal ρ < discreteAnisotropicExitThresholdENNReal F C A →
      closure (discreteAnisotropicReachableSet F C ρ A) ⊆ Q) :
    discreteAnisotropicIntensity F C A = discreteClosedExitThreshold F C A := by
  rw [discreteAnisotropicIntensity_def, discreteClosedExitThreshold_def,
    discreteAnisotropicIntensityENNReal_eq_closedExitThreshold hC hF hA hconf]
end FirstContactCharacterization
end DiscreteAnisotropicIntensity

end Papers.arxiv_2608_02933
