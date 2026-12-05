module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.DiskSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Disk Essential Weights and Inclusion Bridges for `arXiv:2610.11902` (Section 2.3–2.4)

Develops the unit-disc essential-weight machinery and sequence-to-disk bridge results from
Sections 2.3–2.4 of Gerhard Schindl, *The differentiation and integration operator on weighted
spaces of analytic functions in the weight sequence setting* (`arXiv:2610.11902`): radial
dilations into `WeightedDiskZero`, the associated growth function `diskAssociatedGrowth`, essential
disk weights `diskEssentialWeight` and `IsEssentialDiskWeight`, log-convexity implying
essentiality, continuous and set-theoretic inclusion characterizations on `WeightedDiskInfty` and
`WeightedDiskZero`, properties of `seqDiskWeight`, and the
four-way sequence-induced disk inclusion theorem.

## Source correspondence

* Section 2.3: `diskAssociatedGrowth`, `diskEssentialWeight`,
  `IsEssentialDiskWeight`, `le_diskEssentialWeight`, `norm_apply_mul_diskEssentialWeight_le`.
* Section 2.4: `isDiskWeight_seqDiskWeight`,
  `isLogConvexDiskWeight_seqDiskWeight`, `isEssentialDiskWeight_seqDiskWeight`,
  `isNormalizedDiskWeight_seqDiskWeight`, `isEssentialDiskWeight_of_logConvex`.
* Section 2.4: `diskWeightPreceq_iff_exists_inclusionCLM_infty`,
  `diskWeightPreceq_iff_forall_bddAbove_infty`, `diskWeightPreceq_iff_exists_inclusionCLM_zero`,
  `diskWeightPreceq_iff_forall_tendsto_zero`, `diskWeightPreceq_seqDiskWeight_iff`,
  `diskSeq_inclusion_tfae`, `diskSeq_setInclusion_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter Metric Set Topology

/-! ### Section 1: Radial Dilations on `WeightedDiskInfty` -/

private lemma norm_mem_Ico {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩

private lemma real_mul_mem_ball {t : ℝ} {z : ℂ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma ofReal_mem_ball {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2

/-- Radial dilation `z ↦ f (s * z)` maps `WeightedDiskInfty v hv` contractively into
`WeightedDiskZero v hv` for every `s ∈ [0, 1)`. -/
def diskInfty_radDil {v : ℝ → ℝ} {hv : IsDiskWeight v} (f : WeightedDiskInfty v hv)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) : WeightedDiskZero v hv :=
  WeightedDiskZero.mkOfDifferentiableOn (fun z : ℂ ↦ f ((s : ℂ) * z))
    (f.differentiableOn.comp (differentiable_id.const_mul (s : ℂ)).differentiableOn
      fun _ hz ↦ by exact real_mul_mem_ball ⟨hs.1, hs.2.le⟩ hz) <|
    (WeightedDiskZero.tendsto_zero_iff_forall_exists hv (fun z : ℂ ↦ f ((s : ℂ) * z))).mpr
      fun ε hε ↦ by
        have hM : 0 < ‖f‖ / v s + 1 := add_pos_of_nonneg_of_pos
          (div_nonneg (norm_nonneg f) (hv.nonneg hs)) zero_lt_one
        obtain ⟨r, hr, hrv⟩ := hv.exists_radius_lt (div_pos hε hM)
        refine ⟨r, hr, fun z hz hrz ↦ ?_⟩
        have hsz_le : ‖(s : ℂ) * z‖ ≤ s := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          exact mul_le_of_le_one_right hs.1 (mem_ball_zero_iff.mp hz).le
        have hszB : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 :=
          mem_ball_zero_iff.mpr (hsz_le.trans_lt hs.2)
        have hf_bd : ‖f ((s : ℂ) * z)‖ ≤ ‖f‖ / v s :=
          (le_div_iff₀ (hv.pos hs)).mpr <| (mul_le_mul_of_nonneg_left
            (hv.antitoneOn (norm_mem_Ico hszB) hs hsz_le) (norm_nonneg _)).trans
            (f.norm_apply_mul_le hszB)
        calc ‖f ((s : ℂ) * z)‖ * v ‖z‖ ≤ (‖f‖ / v s + 1) * v ‖z‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (hv.nonneg (norm_mem_Ico hz))
          _ < (‖f‖ / v s + 1) * (ε / (‖f‖ / v s + 1)) := mul_lt_mul_of_pos_left (hrv z hz hrz) hM
          _ = ε := mul_div_cancel₀ ε hM.ne'

@[simp, grind =] theorem diskInfty_radDil_apply_of_mem {v : ℝ → ℝ} {hv : IsDiskWeight v}
    (f : WeightedDiskInfty v hv) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : diskInfty_radDil f hs z = f ((s : ℂ) * z) :=
  WeightedDiskZero.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- Radial dilation is contractive: `‖diskInfty_radDil f hs‖ ≤ ‖f‖`. -/
theorem norm_diskInfty_radDil_le {v : ℝ → ℝ} {hv : IsDiskWeight v} (f : WeightedDiskInfty v hv)
    {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) : ‖diskInfty_radDil f hs‖ ≤ ‖f‖ := by
  rw [WeightedDiskZero.norm_eq_toInfty]
  refine WeightedDiskInfty.norm_le_of_forall_mul_le _ fun z hz ↦ ?_
  rw [WeightedDiskZero.toInfty_apply, diskInfty_radDil_apply_of_mem f hs hz]
  have hszB : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := real_mul_mem_ball ⟨hs.1, hs.2.le⟩ hz
  have hsz_le : ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg z) hs.2.le
  exact (mul_le_mul_of_nonneg_left
    (hv.antitoneOn (norm_mem_Ico hszB) (norm_mem_Ico hz) hsz_le)
    (norm_nonneg _)).trans (f.norm_apply_mul_le hszB)

/-! ### Section 2: Essential Disk Weights and Log-Convexity -/

/-- The associated growth function `⨆ f ∈ B_{1/v}(𝔻), ‖f z‖` of a radial weight `v` on the
open unit disc. -/
def diskAssociatedGrowth (v : ℝ → ℝ) (z : ℂ) : ℝ :=
  ⨆ f : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1}, ‖f.1 z‖

theorem diskAssociatedGrowth_def (v : ℝ → ℝ) (z : ℂ) :
    diskAssociatedGrowth v z =
      ⨆ f : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
          ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1}, ‖f.1 z‖ := rfl

/-- Nonnegativity of `diskAssociatedGrowth`. -/
theorem diskAssociatedGrowth_nonneg (v : ℝ → ℝ) (z : ℂ) : 0 ≤ diskAssociatedGrowth v z :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

private lemma diskAssociatedGrowth_bddAbove {v : ℝ → ℝ} (hv : IsDiskWeight v)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    BddAbove (Set.range fun f : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1} ↦ ‖f.1 z‖) :=
  ⟨(v ‖z‖)⁻¹, by
    rintro _ ⟨f, rfl⟩; dsimp only
    exact ((le_div_iff₀ (hv.pos (norm_mem_Ico hz))).mpr (f.2.2 z hz)).trans_eq (one_div _)⟩

/-- Upper bound `diskAssociatedGrowth v z ≤ (v ‖z‖)⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
theorem diskAssociatedGrowth_le_inv {v : ℝ → ℝ} (hv : IsDiskWeight v)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : diskAssociatedGrowth v z ≤ (v ‖z‖)⁻¹ := by
  have hne : Nonempty {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1} :=
    ⟨⟨0, differentiableOn_const 0, fun _ _ ↦ by simp⟩⟩
  exact ciSup_le fun f ↦
    ((le_div_iff₀ (hv.pos (norm_mem_Ico hz))).mpr (f.2.2 z hz)).trans_eq (one_div _)

private lemma inv_zero_le_diskAssociatedGrowth {v : ℝ → ℝ} (hv : IsDiskWeight v)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (v 0)⁻¹ ≤ diskAssociatedGrowth v z := by
  have hv0 : 0 < v 0 := hv.pos (left_mem_Ico.mpr zero_lt_one)
  let fc : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1} :=
    ⟨fun _ ↦ (((v 0)⁻¹ : ℝ) : ℂ), differentiableOn_const _, fun w hw ↦ by
      dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le), inv_mul_le_iff₀ hv0,
        mul_one]
      exact hv.le_zero (norm_mem_Ico hw)⟩
  have hle : ‖fc.1 z‖ ≤ diskAssociatedGrowth v z :=
    le_ciSup (diskAssociatedGrowth_bddAbove hv hz) fc
  rwa [show ‖fc.1 z‖ = (v 0)⁻¹ by simp [fc, abs_of_pos hv0]] at hle

/-- Strict positivity of `diskAssociatedGrowth v z` on `Metric.ball (0 : ℂ) 1`. -/
theorem diskAssociatedGrowth_pos {v : ℝ → ℝ} (hv : IsDiskWeight v)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < diskAssociatedGrowth v z :=
  (inv_pos.mpr (hv.pos (left_mem_Ico.mpr zero_lt_one))).trans_le
    (inv_zero_le_diskAssociatedGrowth hv hz)

/-- `diskAssociatedGrowth v` is radial on `ℂ`: it depends only on `‖z‖`. -/
theorem diskAssociatedGrowth_radial (v : ℝ → ℝ) {z w : ℂ} (hzw : ‖z‖ = ‖w‖) :
    diskAssociatedGrowth v z = diskAssociatedGrowth v w := by
  by_cases hz0 : z = 0
  · subst hz0; have hw0 : w = 0 := norm_eq_zero.mp (by simpa using hzw.symm); subst hw0; rfl
  · let u : ℂ := w / z
    have hu_norm : ‖u‖ = 1 := by rw [norm_div, ← hzw, div_self (norm_ne_zero_iff.mpr hz0)]
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
    have hinv_norm : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu_norm, inv_one]
    let B := {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖f ζ‖ * v ‖ζ‖ ≤ 1}
    let rot : ∀ c : ℂ, ‖c‖ = 1 → B → B := fun c hc f ↦
      ⟨fun ζ ↦ f.1 (c * ζ),
        f.2.1.comp (differentiable_id.const_mul c).differentiableOn fun ζ hζ ↦ by
          rw [mem_ball_zero_iff, norm_mul, hc, one_mul]; exact mem_ball_zero_iff.mp hζ,
        fun ζ hζ ↦ by
          have hmem : c * ζ ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, hc, one_mul]; exact mem_ball_zero_iff.mp hζ
          simpa [norm_mul, hc] using f.2.2 (c * ζ) hmem⟩
    let e : B ≃ B :=
      { toFun := rot u hu_norm, invFun := rot u⁻¹ hinv_norm
        left_inv := fun f ↦ Subtype.ext (funext fun ζ ↦ by
          change f.1 (u * (u⁻¹ * ζ)) = f.1 ζ; rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul])
        right_inv := fun f ↦ Subtype.ext (funext fun ζ ↦ by
          change f.1 (u⁻¹ * (u * ζ)) = f.1 ζ; rw [← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]) }
    rw [diskAssociatedGrowth_def, diskAssociatedGrowth_def, ← e.iSup_comp]
    congr 1; funext f; simp [e, rot, u, div_mul_cancel₀ w hz0]

/-- The essential (associated) disk weight `(diskAssociatedGrowth v t)⁻¹`. -/
def diskEssentialWeight (v : ℝ → ℝ) (t : ℝ) : ℝ := (diskAssociatedGrowth v (t : ℂ))⁻¹

theorem diskEssentialWeight_def (v : ℝ → ℝ) (t : ℝ) :
    diskEssentialWeight v t = (diskAssociatedGrowth v (t : ℂ))⁻¹ := rfl

/-- A radial weight `v` is essential if `v ∼ diskEssentialWeight v` on
`[0, 1)`. -/
def IsEssentialDiskWeight (v : ℝ → ℝ) : Prop := DiskWeightEquiv v (diskEssentialWeight v)

@[simp, grind =] theorem isEssentialDiskWeight_iff (v : ℝ → ℝ) :
    IsEssentialDiskWeight v ↔ DiskWeightEquiv v (diskEssentialWeight v) := Iff.rfl

/-- Every disk weight satisfies `v t ≤ diskEssentialWeight v t` on `[0, 1)`. -/
theorem le_diskEssentialWeight {v : ℝ → ℝ} (hv : IsDiskWeight v) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) : v t ≤ diskEssentialWeight v t := by
  have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := ofReal_mem_ball ht
  have hle : diskAssociatedGrowth v (t : ℂ) ≤ (v t)⁻¹ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using diskAssociatedGrowth_le_inv hv htB
  rw [diskEssentialWeight_def]
  exact (le_inv_comm₀ (hv.pos ht) (diskAssociatedGrowth_pos hv htB)).mpr hle

/-- Pointwise weighted bound with the essential weight `diskEssentialWeight v`. -/
theorem norm_apply_mul_diskEssentialWeight_le {v : ℝ → ℝ} (hv : IsDiskWeight v)
    (f : WeightedDiskInfty v hv) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ * diskEssentialWeight v ‖z‖ ≤ ‖f‖ := by
  by_cases hf : ‖f‖ = 0
  · have hf0 : f = 0 := norm_eq_zero.mp hf; subst hf0; simp
  · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
    let g : {g : ℂ → ℂ // DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ * v ‖w‖ ≤ 1} :=
      ⟨fun w ↦ ((‖f‖⁻¹ : ℝ) : ℂ) * f w,
        DifferentiableOn.mul (differentiableOn_const _) f.differentiableOn, fun w hw ↦ by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hfpos.le),
            mul_assoc, inv_mul_le_iff₀ hfpos, mul_one]
          exact f.norm_apply_mul_le hw⟩
    have hrad : diskAssociatedGrowth v z = diskAssociatedGrowth v ((‖z‖ : ℝ) : ℂ) :=
      diskAssociatedGrowth_radial v (by simp)
    have hle : ‖f‖⁻¹ * ‖f z‖ ≤ diskAssociatedGrowth v ((‖z‖ : ℝ) : ℂ) := by
      have h1 : ‖g.1 z‖ ≤ diskAssociatedGrowth v ((‖z‖ : ℝ) : ℂ) :=
        hrad ▸ le_ciSup (diskAssociatedGrowth_bddAbove hv hz) g
      simpa [g, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hfpos.le)] using h1
    rw [inv_mul_le_iff₀ hfpos] at hle; rw [diskEssentialWeight_def]
    exact (mul_inv_le_iff₀ (hrad ▸ diskAssociatedGrowth_pos hv hz)).mpr
      (by simpa [mul_comm] using hle)

/-- Right-derivative specification and supporting power bound for a log-convex disk weight `v` at
`r ∈ (0, 1)`. -/
theorem diskWeight_rightDeriv_spec {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let ψ : ℝ → ℝ := fun t ↦ -Real.log (v (Real.exp t))
    let s : ℝ := derivWithin ψ (Set.Ioi (Real.log r)) (Real.log r)
    0 ≤ s ∧ (∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ρ ^ s * v ρ ≤ r ^ s * v r) ∧
      HasDerivWithinAt v (-(v r * s / r)) (Set.Ioi r) r ∧
      derivWithin v (Set.Ioi r) r = -(v r * s / r) := by
  intro ψ s
  have hlogr : Real.log r < 0 := Real.log_neg hr.1 hr.2
  have hmem : Real.log r ∈ interior (Set.Iio (0 : ℝ)) := by rwa [isOpen_Iio.interior_eq]
  have hψ_d : HasDerivWithinAt ψ s (Set.Ioi (Real.log r)) (Real.log r) :=
    hv.convexOn.hasDerivWithinAt_rightDeriv_of_mem_interior hmem
  have hψ_mono : MonotoneOn ψ (Set.Iio (0 : ℝ)) := fun a ha b hb hab ↦ neg_le_neg <|
    Real.log_le_log (hv.isDiskWeight.pos ⟨(Real.exp_pos b).le, Real.exp_lt_one_iff.mpr hb⟩)
      (hv.isDiskWeight.antitoneOn ⟨(Real.exp_pos a).le, Real.exp_lt_one_iff.mpr ha⟩
        ⟨(Real.exp_pos b).le, Real.exp_lt_one_iff.mpr hb⟩ (Real.exp_le_exp.mpr hab))
  have hs_nn : 0 ≤ s :=
    ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hψ_d)
    (by filter_upwards [Ioo_mem_nhdsGT hlogr] with t ht
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hψ_mono hlogr ht.2 ht.1.le)) (sub_pos.mpr ht.1).le)
  have hline : ∀ t < (0 : ℝ), ψ (Real.log r) + s * (t - Real.log r) ≤ ψ t := fun t ht ↦ by
    rcases lt_trichotomy t (Real.log r) with hlt | rfl | hgt
    · have h3 := (hv.convexOn.slope_le_leftDeriv_of_mem_interior ht hmem hlt).trans
        (hv.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hmem)
      rw [slope_def_field] at h3; linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp h3]
    · simp
    · have h1 := hv.convexOn.rightDeriv_le_slope_of_mem_interior hmem ht hgt
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at h1; linarith
  have hrpow : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ρ ^ s * v ρ ≤ r ^ s * v r := fun ρ hρ ↦ by
    have hlin := hline (Real.log ρ) (Real.log_neg hρ.1 hρ.2)
    simp only [ψ, Real.exp_log hr.1, Real.exp_log hρ.1] at hlin
    have hexp := Real.exp_le_exp.mpr (show Real.log ρ * s + Real.log (v ρ) ≤
      Real.log r * s + Real.log (v r) by linarith)
    rwa [Real.exp_add, Real.exp_add, Real.exp_log (hv.isDiskWeight.pos (Ioo_subset_Ico_self hρ)),
      Real.exp_log (hv.isDiskWeight.pos (Ioo_subset_Ico_self hr)),
      ← Real.rpow_def_of_pos hρ.1, ← Real.rpow_def_of_pos hr.1] at hexp
  have hv_deriv : HasDerivWithinAt v (-(v r * s / r)) (Set.Ioi r) r := by
    have hcomp := hψ_d.comp r (Real.hasDerivAt_log hr.1.ne').hasDerivWithinAt
      (s := Set.Ioi r) (fun ρ (hρ : ρ ∈ Set.Ioi r) ↦ Real.log_lt_log hr.1 hρ)
    have hexp_d := (Real.hasDerivAt_exp _).comp_hasDerivWithinAt r hcomp.fun_neg
    have hval : v r = Real.exp (-ψ (Real.log r)) := by
      simp [ψ, Real.exp_log hr.1, Real.exp_log (hv.isDiskWeight.pos (Ioo_subset_Ico_self hr))]
    have hev : v =ᶠ[𝓝[>] r] fun ρ ↦ Real.exp (-ψ (Real.log ρ)) := by
      filter_upwards [Ioo_mem_nhdsGT hr.2] with ρ hρ
      have hρ_pos : 0 < ρ := hr.1.trans hρ.1
      simp [ψ, Real.exp_log hρ_pos, Real.exp_log (hv.isDiskWeight.pos ⟨hρ_pos.le, hρ.2⟩)]
    convert hexp_d.congr_of_eventuallyEq hev hval using 1
    dsimp only [Function.comp_apply]; rw [← hval]; ring
  exact ⟨hs_nn, hrpow, hv_deriv, hv_deriv.derivWithin (uniqueDiffWithinAt_Ioi r)⟩

/-- Monomial norm bound at the right-derivative critical degree for a log-convex disk weight. -/
theorem norm_diskMonomial_le {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v)
    {r : ℝ} (hr : r ∈ Set.Ico (1 / 2 : ℝ) 1) :
    let ψ : ℝ → ℝ := fun t ↦ -Real.log (v (Real.exp t))
    let s : ℝ := derivWithin ψ (Set.Ioi (Real.log r)) (Real.log r)
    let n : ℕ := ⌈s⌉₊
    ‖diskMonomial hv.isDiskWeight n‖ ≤ 2 * r ^ n * v r := by
  intro ψ s n
  have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨hs_nn, hrpow, _, _⟩ := diskWeight_rightDeriv_spec hv hr_ioo
  have hs_nn' : 0 ≤ s := hs_nn
  have hrpow' : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ρ ^ s * v ρ ≤ r ^ s * v r := hrpow
  have hs_le : s ≤ (n : ℝ) := Nat.le_ceil s
  have hn_lt : (n : ℝ) < s + 1 := Nat.ceil_lt_add_one hs_nn'
  refine WeightedDiskInfty.norm_le_of_forall_mul_le _ fun z hz ↦ ?_
  rw [diskMonomial_apply_of_mem hv.isDiskWeight n hz]
  by_cases hz0 : z = 0
  · subst hz0; by_cases hn0 : n = 0
    · have hs0 : s = 0 := le_antisymm (by simpa [hn0] using hs_le) hs_nn'
      have hcont0 : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) :=
        (hv.isDiskWeight.continuousOn (0 : ℝ) (left_mem_Ico.mpr zero_lt_one)).mono_left <|
          nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one,
            fun _ hx ↦ ⟨hx.2.le, hx.1⟩⟩)
      have hv0_le : v 0 ≤ v r := le_of_tendsto hcont0 (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
        have h := hrpow' ρ hρ; rwa [hs0, Real.rpow_zero, Real.rpow_zero, one_mul, one_mul] at h)
      have hvr_pos : 0 < v r := hv.isDiskWeight.pos ⟨hr_ioo.1.le, hr.2⟩
      simp only [hn0, pow_zero, norm_one, one_mul, norm_zero, mul_one]; linarith
    · simp only [zero_pow hn0, norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hr_ioo.1.le n))
        (hv.isDiskWeight.nonneg ⟨hr_ioo.1.le, hr.2⟩)
  · have hρ_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hρ_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h3 : r ^ (s - (n : ℝ)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_ge hr_ioo.1 hr.2.le (by linarith)).trans <|
        (Real.rpow_neg_one r).trans_le ((inv_anti₀ (by positivity) hr.1).trans_eq (by norm_num))
    have hsplit : r ^ s = r ^ (s - (n : ℝ)) * r ^ n := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_add hr_ioo.1, sub_add_cancel]
    rw [norm_pow, ← Real.rpow_natCast ‖z‖ n]
    calc ‖z‖ ^ (n : ℝ) * v ‖z‖ ≤ ‖z‖ ^ s * v ‖z‖ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt.le hs_le)
            (hv.isDiskWeight.nonneg (norm_mem_Ico hz))
      _ ≤ r ^ s * v r := hrpow' ‖z‖ ⟨hρ_pos, hρ_lt⟩
      _ = r ^ (s - (n : ℝ)) * (r ^ n * v r) := by rw [hsplit, mul_assoc]
      _ ≤ 2 * (r ^ n * v r) := mul_le_mul_of_nonneg_right h3
            (mul_nonneg (pow_nonneg hr_ioo.1.le n) (hv.isDiskWeight.nonneg ⟨hr_ioo.1.le, hr.2⟩))
      _ = 2 * r ^ n * v r := (mul_assoc _ _ _).symm

/-- Every log-convex disk weight is essential (`v ∼ diskEssentialWeight v`). -/
theorem isEssentialDiskWeight_of_logConvex {v : ℝ → ℝ}
    (hv : IsLogConvexDiskWeight v) : IsEssentialDiskWeight v := by
  refine ⟨?_, ⟨1, le_rfl, fun t ht ↦ by
    rw [one_mul]; exact le_diskEssentialWeight hv.isDiskWeight ht⟩⟩
  have hv0_pos : 0 < v 0 := hv.isDiskWeight.pos (left_mem_Ico.mpr zero_lt_one)
  have hvhalf_pos : 0 < v (1 / 2) := hv.isDiskWeight.pos ⟨by norm_num, by norm_num⟩
  let C : ℝ := max 2 (v 0 / v (1 / 2))
  have hC_pos : 0 < C := lt_of_lt_of_le two_pos (le_max_left 2 _)
  refine ⟨C, le_trans (by norm_num) (le_max_left 2 _), fun r hr ↦ ?_⟩
  have hrB : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := ofReal_mem_ball hr
  have hpos : 0 < diskAssociatedGrowth v (r : ℂ) := diskAssociatedGrowth_pos hv.isDiskWeight hrB
  have hvr_pos : 0 < v r := hv.isDiskWeight.pos hr
  rw [diskEssentialWeight_def]; refine (inv_le_comm₀ (mul_pos hC_pos hvr_pos) hpos).mp ?_
  by_cases hrhalf : r < 1 / 2
  · exact (inv_anti₀ hv0_pos <| by
      calc v 0 = (v 0 / v (1 / 2)) * v (1 / 2) := (div_mul_cancel₀ _ hvhalf_pos.ne').symm
        _ ≤ C * v r := mul_le_mul (le_max_right _ _)
            (hv.isDiskWeight.antitoneOn hr ⟨by norm_num, by norm_num⟩ hrhalf.le)
            hvhalf_pos.le hC_pos.le).trans (inv_zero_le_diskAssociatedGrowth hv.isDiskWeight hrB)
  · have hr_ico : r ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_of_not_gt hrhalf, hr.2⟩
    have hr_pos : 0 < r := by linarith [hr_ico.1]
    let n : ℕ := ⌈derivWithin (fun t ↦ -Real.log (v (Real.exp t)))
      (Set.Ioi (Real.log r)) (Real.log r)⌉₊
    have hnorm : ‖diskMonomial hv.isDiskWeight n‖ ≤ 2 * r ^ n * v r :=
      norm_diskMonomial_le hv hr_ico
    have hden_pos : 0 < 2 * r ^ n * v r := by positivity
    let f : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1} :=
      ⟨fun z ↦ (((2 * r ^ n * v r)⁻¹ : ℝ) : ℂ) * z ^ n,
        DifferentiableOn.mul (differentiableOn_const _) (differentiable_pow n).differentiableOn,
        fun w hw ↦ by
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le),
            mul_assoc, inv_mul_le_iff₀ hden_pos, mul_one]
          have h1 := (diskMonomial hv.isDiskWeight n).norm_apply_mul_le hw
          rw [diskMonomial_apply_of_mem hv.isDiskWeight n hw] at h1; exact h1.trans hnorm⟩
    have hle : ‖f.1 (r : ℂ)‖ ≤ diskAssociatedGrowth v (r : ℂ) :=
      le_ciSup (diskAssociatedGrowth_bddAbove hv.isDiskWeight hrB) f
    have hval : ‖f.1 (r : ℂ)‖ = (2 * v r)⁻¹ := by
      change ‖(((2 * r ^ n * v r)⁻¹ : ℝ) : ℂ) * (r : ℂ) ^ n‖ = (2 * v r)⁻¹
      rw [norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), Real.norm_of_nonneg hr.1]
      field_simp [pow_ne_zero n hr_pos.ne', hvr_pos.ne']
    rw [hval] at hle
    exact (inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left 2 _) hvr_pos.le)).trans hle

/-! ### Section 3: Inclusion Characterizations for General Disk Weights -/

private noncomputable def diskInftyOfUnitBall {v : ℝ → ℝ} (hv : IsDiskWeight v)
    (f : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1}) : WeightedDiskInfty v hv :=
  WeightedDiskInfty.mkOfDifferentiableOn f.1 f.2.1 ⟨1, by rintro _ ⟨w, rfl⟩; exact f.2.2 w.1 w.2⟩

private lemma diskInftyOfUnitBall_apply_of_mem {v : ℝ → ℝ} (hv : IsDiskWeight v)
    (f : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1})
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    diskInftyOfUnitBall hv f w = f.1 w :=
  WeightedDiskInfty.mkOfDifferentiableOn_apply_of_mem f.2.1 _ hw

private lemma norm_diskInftyOfUnitBall_le {v : ℝ → ℝ} (hv : IsDiskWeight v)
    (f : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v ‖w‖ ≤ 1}) :
    ‖diskInftyOfUnitBall hv f‖ ≤ 1 :=
  WeightedDiskInfty.norm_le_of_forall_mul_le _ fun w hw ↦ by
    rw [diskInftyOfUnitBall_apply_of_mem hv f hw]; exact f.2.2 w hw

private lemma diskWeightPreceq_of_associatedGrowth_le {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (hess : IsEssentialDiskWeight v₁)
    {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ∀ f : {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v₁ ‖w‖ ≤ 1},
        ‖f.1 (t : ℂ)‖ * v₂ t ≤ M) : DiskWeightPreceq v₁ v₂ := by
  rcases hess.1 with ⟨C_ess, _, h_ess⟩
  refine ⟨max (M * C_ess) 1, le_max_right _ _, fun t ht ↦ ?_⟩
  have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := ofReal_mem_ball ht
  have hv₂_pos : 0 < v₂ t := hv₂.pos ht
  have hne : Nonempty {f : ℂ → ℂ // DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ * v₁ ‖w‖ ≤ 1} :=
    ⟨⟨0, differentiableOn_const 0, fun _ _ ↦ by simp⟩⟩
  have hG_le : diskAssociatedGrowth v₁ (t : ℂ) ≤ M / v₂ t :=
    ciSup_le fun f ↦ (le_div_iff₀ hv₂_pos).mpr (hbd t ht f)
  have hv₂_le : v₂ t ≤ M * diskEssentialWeight v₁ t := by
    rw [diskEssentialWeight_def]
    exact (le_mul_inv_iff₀ (diskAssociatedGrowth_pos hv₁ htB)).mpr
      (by simpa [mul_comm] using (le_div_iff₀ hv₂_pos).mp hG_le)
  calc v₂ t ≤ M * diskEssentialWeight v₁ t := hv₂_le
    _ ≤ M * (C_ess * v₁ t) := mul_le_mul_of_nonneg_left (h_ess t ht) hM
    _ = M * C_ess * v₁ t := (mul_assoc _ _ _).symm
    _ ≤ max (M * C_ess) 1 * v₁ t := mul_le_mul_of_nonneg_right (le_max_left _ _) (hv₁.nonneg ht)

/-- Continuous inclusion characterization for `WeightedDiskInfty`: when `v₁` is essential,
`v₁ ⪯ v₂` iff there exists a continuous linear inclusion `H^∞_{v₁}(𝔻) →L[ℂ] H^∞_{v₂}(𝔻)`
agreeing with the identity on `Metric.ball 0 1`. -/
theorem diskWeightPreceq_iff_exists_inclusionCLM_infty {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (hess : IsEssentialDiskWeight v₁) :
    DiskWeightPreceq v₁ v₂ ↔
      ∃ T : WeightedDiskInfty v₁ hv₁ →L[ℂ] WeightedDiskInfty v₂ hv₂,
        ∀ (f : WeightedDiskInfty v₁ hv₁) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 → T f z = f z := by
  refine ⟨fun h ↦ ⟨WeightedDiskInfty.inclusionCLM hv₁ hv₂ h, fun _ _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨T, hT⟩
  refine diskWeightPreceq_of_associatedGrowth_le hv₁ hv₂ hess (norm_nonneg T) fun t ht f ↦ ?_
  have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := ofReal_mem_ball ht
  let F : WeightedDiskInfty v₁ hv₁ := diskInftyOfUnitBall hv₁ f
  have h1 := (T F).norm_apply_mul_le htB
  rw [hT F (t : ℂ) htB, diskInftyOfUnitBall_apply_of_mem hv₁ f htB,
    Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
  exact h1.trans <| (T.le_opNorm F).trans <|
    (mul_le_mul_of_nonneg_left (norm_diskInftyOfUnitBall_le hv₁ f)
      (norm_nonneg T)).trans_eq (mul_one _)

/-- Set-theoretic inclusion characterization for `WeightedDiskInfty`: when `v₁` is essential,
`v₁ ⪯ v₂` iff every element of `H^∞_{v₁}(𝔻)` has bounded `v₂`-weighted modulus on `ball 0 1`. -/
theorem diskWeightPreceq_iff_forall_bddAbove_infty {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (hess : IsEssentialDiskWeight v₁) :
    DiskWeightPreceq v₁ v₂ ↔
      ∀ f : WeightedDiskInfty v₁ hv₁,
        BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.1‖ * v₂ ‖z.1‖) := by
  refine ⟨fun h f ↦ (WeightedDiskInfty.inclusionCLM hv₁ hv₂ h f).bddAbove, fun h ↦ ?_⟩
  refine (diskWeightPreceq_iff_exists_inclusionCLM_infty hv₁ hv₂ hess).mpr ?_
  let L : WeightedDiskInfty v₁ hv₁ →ₗ[ℂ] WeightedDiskInfty v₂ hv₂ :=
    { toFun := fun f ↦ ⟨f, f.differentiableOn, h f, fun z hz ↦ f.eq_zero_of_notMem hz⟩
      map_add' := fun _ _ ↦ WeightedDiskInfty.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ WeightedDiskInfty.ext fun _ _ ↦ rfl }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u x y hux huy ↦ ?_, fun _ _ _ ↦ rfl⟩
  exact WeightedDiskInfty.ext fun z hz ↦ tendsto_nhds_unique
    (WeightedDiskInfty.tendsto_apply_of_tendsto huy hz)
    (WeightedDiskInfty.tendsto_apply_of_tendsto hux hz)

/-- Continuous inclusion characterization for `WeightedDiskZero`: when `v₁` is essential,
`v₁ ⪯ v₂` iff there exists a continuous linear inclusion `H^0_{v₁}(𝔻) →L[ℂ] H^0_{v₂}(𝔻)`
agreeing with the identity on `Metric.ball 0 1`. -/
theorem diskWeightPreceq_iff_exists_inclusionCLM_zero {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (hess : IsEssentialDiskWeight v₁) :
    DiskWeightPreceq v₁ v₂ ↔
      ∃ T : WeightedDiskZero v₁ hv₁ →L[ℂ] WeightedDiskZero v₂ hv₂,
        ∀ (f : WeightedDiskZero v₁ hv₁) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 → T f z = f z := by
  refine ⟨fun h ↦ ⟨WeightedDiskZero.inclusionCLM hv₁ hv₂ h, fun _ _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨T, hT⟩
  refine diskWeightPreceq_of_associatedGrowth_le hv₁ hv₂ hess (norm_nonneg T) fun t ht f ↦ ?_
  have htB : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := ofReal_mem_ball ht
  let F : WeightedDiskInfty v₁ hv₁ := diskInftyOfUnitBall hv₁ f
  have hcont : Tendsto (fun s : ℝ ↦ ‖f.1 ((s : ℂ) * (t : ℂ))‖ * v₂ t)
      (𝓝[<] 1) (𝓝 (‖f.1 (t : ℂ)‖ * v₂ t)) := by
    have hmul : Tendsto (fun s : ℝ ↦ (s : ℂ) * (t : ℂ)) (𝓝[<] 1) (𝓝 ((1 : ℂ) * (t : ℂ))) :=
      ((Complex.continuous_ofReal.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hmul
    exact (((f.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds htB)).tendsto.comp
      hmul).norm).mul_const (v₂ t)
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  have hs_ico : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hstB : (s : ℂ) * (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    real_mul_mem_ball ⟨hs.1.le, hs.2.le⟩ htB
  let Fs : WeightedDiskZero v₁ hv₁ := diskInfty_radDil F hs_ico
  have h1 := (T Fs).norm_apply_mul_le htB
  rw [hT Fs (t : ℂ) htB, diskInfty_radDil_apply_of_mem F hs_ico htB,
    diskInftyOfUnitBall_apply_of_mem hv₁ f hstB, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
  exact h1.trans <| (T.le_opNorm Fs).trans <|
    (mul_le_mul_of_nonneg_left (norm_diskInfty_radDil_le F hs_ico) (norm_nonneg T)).trans <|
    (mul_le_mul_of_nonneg_left (norm_diskInftyOfUnitBall_le hv₁ f)
      (norm_nonneg T)).trans_eq (mul_one _)

/-- Set-theoretic inclusion characterization for `WeightedDiskZero`: when `v₁` is essential,
`v₁ ⪯ v₂` iff every element of `H^0_{v₁}(𝔻)` satisfies the `H^0_{v₂}(𝔻)` boundary vanishing
condition. -/
theorem diskWeightPreceq_iff_forall_tendsto_zero {v₁ v₂ : ℝ → ℝ}
    (hv₁ : IsDiskWeight v₁) (hv₂ : IsDiskWeight v₂) (hess : IsEssentialDiskWeight v₁) :
    DiskWeightPreceq v₁ v₂ ↔
      ∀ f : WeightedDiskZero v₁ hv₁,
        Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.1‖ * v₂ ‖z.1‖)
          (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.1‖) (𝓝[<] 1)) (𝓝 0) := by
  refine ⟨fun h f ↦ (WeightedDiskZero.inclusionCLM hv₁ hv₂ h f).tendsto_zero, fun h ↦ ?_⟩
  refine (diskWeightPreceq_iff_exists_inclusionCLM_zero hv₁ hv₂ hess).mpr ?_
  let L : WeightedDiskZero v₁ hv₁ →ₗ[ℂ] WeightedDiskZero v₂ hv₂ :=
    { toFun := fun f ↦
        ⟨⟨f, f.differentiableOn,
          WeightedDiskZero.bddAbove_of_tendsto_zero hv₂ f.differentiableOn (h f),
          fun z hz ↦ f.eq_zero_of_notMem hz⟩, h f⟩
      map_add' := fun _ _ ↦ WeightedDiskZero.ext fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ WeightedDiskZero.ext fun _ _ ↦ rfl }
  refine ⟨ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u x y hux huy ↦ ?_, fun _ _ _ ↦ rfl⟩
  have hux' := (WeightedDiskZero.toInftyCLM.continuous.tendsto x).comp hux
  have huy' := (WeightedDiskZero.toInftyCLM.continuous.tendsto y).comp huy
  exact WeightedDiskZero.ext fun z hz ↦ tendsto_nhds_unique
    (WeightedDiskInfty.tendsto_apply_of_tendsto huy' hz)
    (WeightedDiskInfty.tendsto_apply_of_tendsto hux' hz)

/-! ### Section 4: Sequence-Induced Disk Weights and `\label{Thm35disk}` -/

/-- Every weight sequence `M` induces a radial disk weight `seqDiskWeight M`. -/
theorem isDiskWeight_seqDiskWeight {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    IsDiskWeight (seqDiskWeight M) := by
  have hmap : Set.MapsTo (fun t : ℝ ↦ 1 / (1 - t)) (Set.Ico (0 : ℝ) 1) (Set.Ici 0) :=
    fun t ht ↦ div_nonneg zero_le_one (sub_pos.mpr ht.2).le
  refine ⟨fun t _ ↦ seqDiskWeight_pos M t, ?_, ?_, ?_⟩
  · exact (Real.continuous_exp.comp hM.continuous_assocFun.neg).continuousOn.comp
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ (sub_pos.mpr ht.2).ne') hmap
  · intro s hs t ht hst
    rw [seqDiskWeight_eq_seqWeight, seqDiskWeight_eq_seqWeight]
    exact hM.antitoneOn_seqWeight (hmap hs) (hmap ht)
      ((one_div_le_one_div (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)).mpr (sub_le_sub_left hst 1))
  · have h1 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 (1 - 1)) :=
      ((continuous_const.sub continuous_id).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hsub0 : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using h1)
        (eventually_mem_nhdsWithin.mono fun _ ht ↦ sub_pos.mpr ht)
    have hinv : Tendsto (fun t : ℝ ↦ 1 / (1 - t)) (𝓝[<] 1) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsub0).congr fun t ↦ (one_div (1 - t)).symm
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
      (hM.tendsto_assocFun_atTop.comp hinv))).congr fun t ↦ (seqDiskWeight_apply M t).symm

/-- `\label{disclogconvexlemma}` (part 1): for any weight sequence `M`, `seqDiskWeight M` is a
log-convex radial disk weight. -/
theorem isLogConvexDiskWeight_seqDiskWeight {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    IsLogConvexDiskWeight (seqDiskWeight M) := by
  refine ⟨isDiskWeight_seqDiskWeight hM, convex_Iio 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  change -(Real.log (seqDiskWeight M (Real.exp (a * x + b * y)))) ≤
    a * (-Real.log (seqDiskWeight M (Real.exp x))) +
      b * (-Real.log (seqDiskWeight M (Real.exp y)))
  have hcomb_lt : a * x + b * y < 0 := convex_Iio (0 : ℝ) hx hy ha hb hab
  have h1c : 0 < 1 - Real.exp (a * x + b * y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr hcomb_lt)
  have h1x : 0 < 1 - Real.exp x := sub_pos.mpr (Real.exp_lt_one_iff.mpr hx)
  have h1y : 0 < 1 - Real.exp y := sub_pos.mpr (Real.exp_lt_one_iff.mpr hy)
  have hlog_le : a * Real.log (1 - Real.exp x) + b * Real.log (1 - Real.exp y) ≤
      Real.log (1 - Real.exp (a * x + b * y)) := by
    have hconv_exp : Real.exp (a * x + b * y) ≤ a * Real.exp x + b * Real.exp y :=
      convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hmono : a * (1 - Real.exp x) + b * (1 - Real.exp y) ≤ 1 - Real.exp (a * x + b * y) := by
      rw [show a * (1 - Real.exp x) + b * (1 - Real.exp y) =
          (a + b) - (a * Real.exp x + b * Real.exp y) by ring, hab]
      linarith
    have hpos_lin : 0 < a * (1 - Real.exp x) + b * (1 - Real.exp y) :=
      convex_Ioi (0 : ℝ) h1x h1y ha hb hab
    exact (strictConcaveOn_log_Ioi.concaveOn.2 h1x h1y ha hb hab).trans
      (Real.log_le_log hpos_lin hmono)
  have hu : 0 < 1 / (1 - Real.exp (a * x + b * y)) := one_div_pos.mpr h1c
  have hux : 0 < 1 / (1 - Real.exp x) := one_div_pos.mpr h1x
  have huy : 0 < 1 / (1 - Real.exp y) := one_div_pos.mpr h1y
  simp only [seqDiskWeight_apply, Real.log_exp, neg_neg]
  rw [assocFun_of_pos M hu, assocFun_of_pos M hux, assocFun_of_pos M huy]
  refine ciSup_le fun p ↦ ?_
  have hsimp : ∀ r : ℝ, 0 < 1 - r →
      Real.log (M 0 * (1 / (1 - r)) ^ p / M p) = -(p : ℝ) * Real.log (1 - r) - Real.log (M p) :=
    fun r hr ↦ by
      rw [hM.zero_eq, one_mul, one_div, inv_pow,
        Real.log_div (inv_pos.mpr (pow_pos hr p)).ne' (hM.ne_zero p), Real.log_inv, Real.log_pow]
      ring
  rw [hsimp _ h1c]
  have hx_le := hM.le_assocFun hux p; rw [assocFun_of_pos M hux, hsimp _ h1x] at hx_le
  have hy_le := hM.le_assocFun huy p; rw [assocFun_of_pos M huy, hsimp _ h1y] at hy_le
  have hmul_p : -(p : ℝ) * Real.log (1 - Real.exp (a * x + b * y)) ≤
      a * (-(p : ℝ) * Real.log (1 - Real.exp x)) + b * (-(p : ℝ) * Real.log (1 - Real.exp y)) := by
    rw [show a * (-(p : ℝ) * Real.log (1 - Real.exp x)) +
        b * (-(p : ℝ) * Real.log (1 - Real.exp y)) =
        -(p : ℝ) * (a * Real.log (1 - Real.exp x) + b * Real.log (1 - Real.exp y)) by ring]
    exact mul_le_mul_of_nonpos_left hlog_le (by linarith [Nat.cast_nonneg (α := ℝ) p])
  have hlogM : Real.log (M p) = a * Real.log (M p) + b * Real.log (M p) := by
    linear_combination Real.log (M p) * hab.symm
  linarith [mul_le_mul_of_nonneg_left hx_le ha, mul_le_mul_of_nonneg_left hy_le hb]

/-- `\label{disclogconvexlemma}` (part 2): for any weight sequence `M`, `seqDiskWeight M` is an
essential disk weight. -/
theorem isEssentialDiskWeight_seqDiskWeight {M : ℕ → ℝ} (hM : IsWeightSeq M) :
    IsEssentialDiskWeight (seqDiskWeight M) :=
  isEssentialDiskWeight_of_logConvex (isLogConvexDiskWeight_seqDiskWeight hM)

/-- For `M ∈ LC` (`IsLCWeightSeq M`), `seqDiskWeight M` is normalized (`seqDiskWeight M 0 = 1`). -/
theorem isNormalizedDiskWeight_seqDiskWeight {M : ℕ → ℝ} (hM : IsLCWeightSeq M) :
    IsNormalizedDiskWeight (seqDiskWeight M) := by
  refine ⟨isDiskWeight_seqDiskWeight hM.isWeightSeq, ?_⟩
  rw [seqDiskWeight_apply, sub_zero, div_one,
    hM.isLogConvexWeightSeq.assocFun_eq_zero_of_le_quotOne (hM.one_le_quotSeq 1), neg_zero,
    Real.exp_zero]

/-- Disk-weight domination `seqDiskWeight M ⪯ seqDiskWeight N` holds iff
`∃ A ≥ 1, ∀ p, N p ≤ A * M p`. -/
theorem diskWeightPreceq_seqDiskWeight_iff {M N : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hN : IsLogConvexWeightSeq N) :
    DiskWeightPreceq (seqDiskWeight M) (seqDiskWeight N) ↔
      ∃ A ≥ (1 : ℝ), ∀ p : ℕ, N p ≤ A * M p := by
  constructor
  · rintro ⟨C, hC, hle⟩
    set A : ℝ := max C (Real.exp (assocFun M 1))
    have hA1 : 1 ≤ A := le_trans hC (le_max_left _ _)
    have hbound : ∀ s ≥ (0 : ℝ), seqWeight N s ≤ A * seqWeight M s := fun s hs ↦ by
      rcases lt_or_ge s 1 with hs1 | hs1
      · have hNs : seqWeight N s ≤ 1 := by
          rw [seqWeight_apply, Real.exp_neg]
          exact inv_le_one_of_one_le₀ (Real.one_le_exp (hN.isWeightSeq.assocFun_nonneg s))
        have hMs : (seqWeight M s)⁻¹ ≤ A := by
          rw [seqWeight_apply, Real.exp_neg, inv_inv]
          exact (Real.exp_le_exp.mpr
            (hM.isWeightSeq.monotoneOn_assocFun hs zero_le_one hs1.le)).trans (le_max_right _ _)
        calc seqWeight N s ≤ 1 := hNs
          _ = (seqWeight M s)⁻¹ * seqWeight M s := (inv_mul_cancel₀ (seqWeight_pos M s).ne').symm
          _ ≤ A * seqWeight M s := mul_le_mul_of_nonneg_right hMs (seqWeight_pos M s).le
      · set t : ℝ := 1 - 1 / s
        have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (div_le_self zero_le_one hs1),
            by have hinv : 0 < 1 / s := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hs1); linarith⟩
        have hdt := hle t ht_mem
        rw [seqDiskWeight_eq_seqWeight, seqDiskWeight_eq_seqWeight,
          show 1 / (1 - t) = s by simp [t]] at hdt
        exact hdt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (seqWeight_pos M s).le)
    refine ⟨A, hA1, fun p ↦ ?_⟩
    have hne : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
    rw [hN.eq_iSup_pow_mul_seqWeight p]
    refine ciSup_le fun ⟨s, hs⟩ ↦ ?_
    calc s ^ p * seqWeight N s ≤ s ^ p * (A * seqWeight M s) :=
          mul_le_mul_of_nonneg_left (hbound s hs) (pow_nonneg hs p)
      _ = A * (s ^ p * seqWeight M s) := by ring
      _ ≤ A * M p := mul_le_mul_of_nonneg_left
          (hM.isWeightSeq.pow_mul_seqWeight_le hs p) (zero_le_one.trans hA1)
  · rintro ⟨A, hA, hle⟩
    refine ⟨A, hA, fun t ht ↦ ?_⟩
    have hspos : 0 < 1 / (1 - t) := one_div_pos.mpr (sub_pos.mpr ht.2)
    have hApos : 0 < A := by linarith
    have hlog : assocFun M (1 / (1 - t)) ≤ assocFun N (1 / (1 - t)) + Real.log A := by
      rw [assocFun_of_pos M hspos]
      refine ciSup_le fun p ↦ ?_
      have hterm : Real.log (M 0 * (1 / (1 - t)) ^ p / M p) ≤
          Real.log (N 0 * (1 / (1 - t)) ^ p / N p) + Real.log A := by
        rw [← Real.log_mul (by positivity [hN.pos 0, hN.pos p]) hApos.ne']
        refine Real.log_le_log (by positivity [hM.pos 0, hM.pos p]) ?_
        rw [hM.zero_eq, hN.zero_eq, one_mul, div_mul_eq_mul_div,
          div_le_div_iff₀ (hM.pos p) (hN.pos p)]
        calc (1 / (1 - t)) ^ p * N p ≤ (1 / (1 - t)) ^ p * (A * M p) :=
              mul_le_mul_of_nonneg_left (hle p) (pow_nonneg hspos.le p)
          _ = (1 / (1 - t)) ^ p * A * M p := by ring
      exact hterm.trans (add_le_add_left (hN.isWeightSeq.le_assocFun hspos p) (Real.log A))
    rw [seqDiskWeight_apply, seqDiskWeight_apply]
    calc Real.exp (-assocFun N (1 / (1 - t)))
        = A * Real.exp (-(assocFun N (1 / (1 - t)) + Real.log A)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg (Real.log A), Real.exp_log hApos,
            mul_left_comm, mul_inv_cancel₀ hApos.ne', mul_one]
      _ ≤ A * Real.exp (-assocFun M (1 / (1 - t))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) hApos.le

/-- `\label{Thm35disk}`: four-way characterization of continuous inclusion between sequence-induced
weighted unit-disc Banach spaces `H^∞_{v_{M,𝔻}}(𝔻)` and `H^0_{v_{M,𝔻}}(𝔻)`. -/
theorem diskSeq_inclusion_tfae {M N : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hN : IsLogConvexWeightSeq N) :
    [ (∃ A ≥ (1 : ℝ), ∀ p : ℕ, N p ≤ A * M p),
      DiskWeightPreceq (seqDiskWeight M) (seqDiskWeight N),
      ∃ T : WeightedDiskInfty (seqDiskWeight M) (isDiskWeight_seqDiskWeight hM.isWeightSeq) →L[ℂ]
          WeightedDiskInfty (seqDiskWeight N) (isDiskWeight_seqDiskWeight hN.isWeightSeq),
        ∀ f z, z ∈ Metric.ball (0 : ℂ) 1 → T f z = f z,
      ∃ T : WeightedDiskZero (seqDiskWeight M) (isDiskWeight_seqDiskWeight hM.isWeightSeq) →L[ℂ]
          WeightedDiskZero (seqDiskWeight N) (isDiskWeight_seqDiskWeight hN.isWeightSeq),
        ∀ f z, z ∈ Metric.ball (0 : ℂ) 1 → T f z = f z ].TFAE := by
  have hess : IsEssentialDiskWeight (seqDiskWeight M) :=
    isEssentialDiskWeight_seqDiskWeight hM.isWeightSeq
  tfae_have 1 ↔ 2 := (diskWeightPreceq_seqDiskWeight_iff hM hN).symm
  tfae_have 2 ↔ 3 := diskWeightPreceq_iff_exists_inclusionCLM_infty
    (isDiskWeight_seqDiskWeight hM.isWeightSeq) (isDiskWeight_seqDiskWeight hN.isWeightSeq) hess
  tfae_have 2 ↔ 4 := diskWeightPreceq_iff_exists_inclusionCLM_zero
    (isDiskWeight_seqDiskWeight hM.isWeightSeq) (isDiskWeight_seqDiskWeight hN.isWeightSeq) hess
  tfae_finish

/-- `\label{Thm35disk}` (set-inclusion form): four-way characterization of set-theoretic inclusion
between sequence-induced weighted unit-disc spaces `H^∞_{v_{M,𝔻}}(𝔻)` and `H^0_{v_{M,𝔻}}(𝔻)`. -/
theorem diskSeq_setInclusion_tfae {M N : ℕ → ℝ} (hM : IsLogConvexWeightSeq M)
    (hN : IsLogConvexWeightSeq N) :
    [ (∃ A ≥ (1 : ℝ), ∀ p : ℕ, N p ≤ A * M p),
      DiskWeightPreceq (seqDiskWeight M) (seqDiskWeight N),
      ∀ f : WeightedDiskInfty (seqDiskWeight M) (isDiskWeight_seqDiskWeight hM.isWeightSeq),
        BddAbove (Set.range fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.1‖ * seqDiskWeight N ‖z.1‖),
      ∀ f : WeightedDiskZero (seqDiskWeight M) (isDiskWeight_seqDiskWeight hM.isWeightSeq),
        Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖f z.1‖ * seqDiskWeight N ‖z.1‖)
          (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖z.1‖) (𝓝[<] 1)) (𝓝 0) ].TFAE := by
  have hess : IsEssentialDiskWeight (seqDiskWeight M) :=
    isEssentialDiskWeight_seqDiskWeight hM.isWeightSeq
  tfae_have 1 ↔ 2 := (diskWeightPreceq_seqDiskWeight_iff hM hN).symm
  tfae_have 2 ↔ 3 := diskWeightPreceq_iff_forall_bddAbove_infty
    (isDiskWeight_seqDiskWeight hM.isWeightSeq) (isDiskWeight_seqDiskWeight hN.isWeightSeq) hess
  tfae_have 2 ↔ 4 := diskWeightPreceq_iff_forall_tendsto_zero
    (isDiskWeight_seqDiskWeight hM.isWeightSeq) (isDiskWeight_seqDiskWeight hN.isWeightSeq) hess
  tfae_finish

/-- Intended-domain witness: `seqDiskWeight (gevreySeq 1)` is normalized, log-convex, and
essential. -/
theorem isNormalized_and_essential_seqDiskWeight_gevreyOne :
    IsNormalizedDiskWeight (seqDiskWeight (gevreySeq 1)) ∧
      IsLogConvexDiskWeight (seqDiskWeight (gevreySeq 1)) ∧
      IsEssentialDiskWeight (seqDiskWeight (gevreySeq 1)) :=
  ⟨isNormalizedDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne,
    isLogConvexDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne.isWeightSeq,
    isEssentialDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne.isWeightSeq⟩

end Papers.arxiv_2610_11902
