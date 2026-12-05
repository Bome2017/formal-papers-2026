module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.DiskSpace.BMOA
public import PaperLib.Analysis.Complex.DiskSpace.BergmanToeplitz
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.Complex.Conformal.Poincare.Ball

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Definitions and Geometric Measure Preliminaries for Bergman Toeplitz Compactness

Shared objects, boundary filters, local averages, and measure-theoretic lemmas for Guangfu Cao,
Li He, and Shuqing Zhang, *Compactness of Toeplitz Operators on the Bergman Space*
(`arXiv:2609.24614`):

1. **Boundary filters**: `diskBoundaryFilter`, `diskUnitBoundaryFilter` ($|a| \to 1^-$ in
   $\mathbb{D}$).
2. **Pseudohyperbolic & Bergman disks**: `bergmanPseudoDisk` ($E_\rho(a)$),
   `bergmanDisk` ($D(a, r) = E_{\tanh r}(a)$), Euclidean center/radius via
   `TauCeti.pseudoHyperbolicCenter` / `TauCeti.pseudoHyperbolicRadius`, openness,
   measurability, and normalized area.
3. **Local Bergman-disk average operators**: `bergmanDiskAvgFun` ($M_\rho\varphi$),
   `bergmanMetricAvgFun`, and `bergmanDiskAvg` in $L^\infty(\mathbb{D})$.
4. **Carleson boxes & averages**: `carlesonBox` ($S(\theta, h)$), area bounds,
   and `carlesonBoxAvg` ($C_h\varphi(\theta)$).
5. **Berezin transform**: `berezinTransform` ($\widetilde{\varphi}(a)$) and kernel
   integral representations.
6. **Upper half-plane $\mathbb{H} = \mathbb{R} \times (0, \infty)$**: `upperHalfPlaneSet`,
   `upperHalfPlaneMeasure` (`separableSpace_lp_one_upperHalfPlane`), `upperHalfPlaneDisk`
   (Euclidean disks of area $\pi r^2$).

## Source correspondence

* `arXiv:2609.24614`:
  - Section 1: `diskBoundaryFilter`, `diskUnitBoundaryFilter`, `bergmanPseudoDisk`, `bergmanDisk`,
    `bergmanDisk_eq_bergmanPseudoDisk`, `carlesonBox`, `carlesonBoxAvg`, `berezinTransform`,
    `berezinTransform_eq_integral`.
  - Section 3 (`\label{sec:necessity}`, `\label{sec:approx}`, `\label{eq:area}`):
    `bergmanPseudoDisk_eq_ball`, `diskAreaMeasure_real_bergmanPseudoDisk`, `bergmanDiskAvgFun`,
    `bergmanDiskAvg`, `upperHalfPlaneSet`, `upperHalfPlaneMeasure`, `upperHalfPlaneDisk`,
    `upperHalfPlaneMeasure_real_disk`.
  - Section 4 (`\label{sec:carleson}`, `\label{eq:boxarea}`):
    `diskAreaMeasure_real_carlesonBox`, `diskAreaMeasure_real_carlesonBox_bounds`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2609_24614

/-! ### 1. Boundary Filters -/

section BoundaryFilters

/-- Filter on `ℂ` representing radial approach $|a| \to 1^-$ from inside `ball (0 : ℂ) 1`. -/
def diskBoundaryFilter : Filter ℂ := (𝓝[<] (1 : ℝ)).comap norm

theorem diskBoundaryFilter_def : diskBoundaryFilter = (𝓝[<] (1 : ℝ)).comap norm := rfl

/-- `diskBoundaryFilter` is nontrivial. -/
instance instNeBotDiskBoundaryFilter : diskBoundaryFilter.NeBot := by
  rw [diskBoundaryFilter_def, Filter.comap_neBot_iff]
  intro s hs
  obtain ⟨R, hR1, hRs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
  let r : ℝ := (max R 0 + 1) / 2
  have hr0 : 0 < r := by positivity
  refine ⟨(r : ℂ), ?_⟩
  rw [Complex.norm_of_nonneg hr0.le]
  exact hRs ⟨by have : R < 1 := mem_Iio.mp hR1; dsimp [r]; linarith [le_max_left R 0],
    by have : max R 0 < 1 := max_lt (mem_Iio.mp hR1) zero_lt_one; dsimp [r]; linarith⟩

/-- Eventually along `diskBoundaryFilter`, points lie in `ball (0 : ℂ) 1`. -/
theorem eventually_mem_ball_diskBoundaryFilter :
    ∀ᶠ a in diskBoundaryFilter, a ∈ ball (0 : ℂ) 1 := by
  rw [diskBoundaryFilter_def, Filter.eventually_comap]
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr x hx
  rw [mem_ball_zero_iff, hx]; exact hr.2

/-- For any `R < 1`, eventually along `diskBoundaryFilter`, `R < ‖a‖`. -/
theorem eventually_norm_gt_diskBoundaryFilter {R : ℝ} (hR : R < 1) :
    ∀ᶠ a in diskBoundaryFilter, R < ‖a‖ := by
  rw [diskBoundaryFilter_def, Filter.eventually_comap]
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr x hx; rw [hx]; exact hr.1

/-- Characterization of convergence along `diskBoundaryFilter` in a pseudometric space. -/
theorem tendsto_diskBoundaryFilter_iff {E : Type*} [PseudoMetricSpace E] {f : ℂ → E} {L : E} :
    Tendsto f diskBoundaryFilter (𝓝 L) ↔
      ∀ ε > 0, ∃ R ∈ Ioo (0 : ℝ) 1, ∀ a ∈ ball (0 : ℂ) 1, R < ‖a‖ → dist (f a) L < ε := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hev : {a : ℂ | dist (f a) L < ε} ∈ diskBoundaryFilter := h ε hε
    rw [diskBoundaryFilter_def, Filter.mem_comap] at hev
    obtain ⟨s, hs, hsf⟩ := hev
    obtain ⟨R, hR1, hRs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
    refine ⟨max R (1 / 2), ⟨by positivity, max_lt (mem_Iio.mp hR1) (by norm_num)⟩,
      fun a ha hRa ↦ hsf (hRs ⟨(le_max_left R _).trans_lt hRa, mem_ball_zero_iff.mp ha⟩)⟩
  · obtain ⟨R, hR, hRa⟩ := h ε hε
    rw [diskBoundaryFilter_def, Filter.eventually_comap]
    filter_upwards [Ioo_mem_nhdsLT hR.2] with r hr a ha
    rw [← ha] at hr; exact hRa a (mem_ball_zero_iff.mpr hr.2) hr.1

/-- Filter on `ball (0 : ℂ) 1` representing approach $|a| \to 1^-$. -/
def diskUnitBoundaryFilter : Filter (ball (0 : ℂ) 1) :=
  (𝓝[<] (1 : ℝ)).comap (fun a : ball (0 : ℂ) 1 ↦ ‖(a : ℂ)‖)

theorem diskUnitBoundaryFilter_def :
    diskUnitBoundaryFilter = (𝓝[<] (1 : ℝ)).comap (fun a : ball (0 : ℂ) 1 ↦ ‖(a : ℂ)‖) := rfl

/-- Pushing forward `diskUnitBoundaryFilter` along `Subtype.val` recovers `diskBoundaryFilter`. -/
theorem map_coe_diskUnitBoundaryFilter :
    diskUnitBoundaryFilter.map (Subtype.val : ball (0 : ℂ) 1 → ℂ) = diskBoundaryFilter := by
  ext s
  rw [Filter.mem_map, diskUnitBoundaryFilter_def, diskBoundaryFilter_def, Filter.mem_comap,
    Filter.mem_comap]
  refine ⟨?_, fun ⟨t, ht, hts⟩ ↦ ⟨t, ht, fun {a} ha ↦ hts (a := a.1) ha⟩⟩
  rintro ⟨t, ht, hts⟩
  exact ⟨t ∩ Ioo 0 1, Filter.inter_mem ht (Ioo_mem_nhdsLT zero_lt_one), fun {a} ha ↦
    hts (a := ⟨a, mem_ball_zero_iff.mpr ha.2.2⟩) ha.1⟩

/-- `diskUnitBoundaryFilter` is nontrivial. -/
instance instNeBotDiskUnitBoundaryFilter : diskUnitBoundaryFilter.NeBot :=
  (Filter.map_neBot_iff Subtype.val).mp
    (map_coe_diskUnitBoundaryFilter.symm ▸ instNeBotDiskBoundaryFilter)

/-- For any `R < 1`, eventually along `diskUnitBoundaryFilter`, `R < ‖(a : ℂ)‖`. -/
theorem eventually_norm_gt_diskUnitBoundaryFilter {R : ℝ} (hR : R < 1) :
    ∀ᶠ a : ball (0 : ℂ) 1 in diskUnitBoundaryFilter, R < ‖(a : ℂ)‖ := by
  rw [diskUnitBoundaryFilter_def, Filter.eventually_comap]
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr a ha; rw [ha]; exact hr.1

/-- The modulus of `a : ball (0 : ℂ) 1` converges to `1` along `diskUnitBoundaryFilter`. -/
theorem tendsto_norm_diskUnitBoundaryFilter :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ ‖(a : ℂ)‖) diskUnitBoundaryFilter (𝓝 1) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

/-- Equivalence between convergence on `ℂ` along `diskBoundaryFilter` and convergence of the
restriction to `ball (0 : ℂ) 1` along `diskUnitBoundaryFilter`. -/
theorem tendsto_comp_diskUnitBoundaryFilter {E : Type*} {f : ℂ → E} {l : Filter E} :
    Tendsto (fun a : ball (0 : ℂ) 1 ↦ f a) diskUnitBoundaryFilter l ↔
      Tendsto f diskBoundaryFilter l := by
  change Tendsto (f ∘ Subtype.val) diskUnitBoundaryFilter l ↔ Tendsto f diskBoundaryFilter l
  rw [← tendsto_map'_iff, map_coe_diskUnitBoundaryFilter]

/-- Characterization of convergence along `diskUnitBoundaryFilter` in a pseudometric space. -/
theorem tendsto_diskUnitBoundaryFilter_iff {E : Type*} [PseudoMetricSpace E]
    {f : ball (0 : ℂ) 1 → E} {L : E} :
    Tendsto f diskUnitBoundaryFilter (𝓝 L) ↔
      ∀ ε > 0, ∃ R ∈ Ioo (0 : ℝ) 1,
        ∀ a : ball (0 : ℂ) 1, R < ‖(a : ℂ)‖ → dist (f a) L < ε := by
  classical
  let g : ℂ → E := fun a ↦ if ha : a ∈ ball (0 : ℂ) 1 then f ⟨a, ha⟩ else L
  have hga : ∀ {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1), g a = f ⟨a, ha⟩ := fun ha ↦ by
    dsimp [g]; split_ifs; rfl
  have hg_coe : (fun a : ball (0 : ℂ) 1 ↦ g a) = f := funext fun a ↦ hga a.2
  rw [← hg_coe, tendsto_comp_diskUnitBoundaryFilter, tendsto_diskBoundaryFilter_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨R, hR, hRa⟩ := h ε hε
    exact ⟨R, hR, fun a hRa' ↦ by simpa [hga a.2] using hRa a.1 a.2 hRa'⟩
  · obtain ⟨R, hR, hRa⟩ := h ε hε
    exact ⟨R, hR, fun a ha hRa' ↦ by simpa [hga ha] using hRa ⟨a, ha⟩ hRa'⟩

end BoundaryFilters

/-! ### 2. Pseudohyperbolic and Bergman Disks -/

section Disks

/-- Pseudohyperbolic disk $E_\rho(a) = \{z \in \mathbb{D} : |\sigma_a(z)| < \rho\}$. -/
def bergmanPseudoDisk (a : ℂ) (ρ : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | ‖Complex.mobiusInvolution a z‖ < ρ}

theorem bergmanPseudoDisk_def (a : ℂ) (ρ : ℝ) :
    bergmanPseudoDisk a ρ = {z ∈ ball (0 : ℂ) 1 | ‖Complex.mobiusInvolution a z‖ < ρ} := rfl

@[simp, grind =]
theorem mem_bergmanPseudoDisk_iff {a z : ℂ} {ρ : ℝ} :
    z ∈ bergmanPseudoDisk a ρ ↔ z ∈ ball (0 : ℂ) 1 ∧ ‖Complex.mobiusInvolution a z‖ < ρ :=
  Iff.rfl

/-- Bergman metric disk $D(a, r) = \{z \in \mathbb{D} : \beta(a, z) < r\}$. -/
def bergmanDisk (a : ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | TauCeti.hyperbolicDist a z < r}

theorem bergmanDisk_def (a : ℂ) (r : ℝ) :
    bergmanDisk a r = {z ∈ ball (0 : ℂ) 1 | TauCeti.hyperbolicDist a z < r} := rfl

@[simp, grind =]
theorem mem_bergmanDisk_iff {a z : ℂ} {r : ℝ} :
    z ∈ bergmanDisk a r ↔ z ∈ ball (0 : ℂ) 1 ∧ TauCeti.hyperbolicDist a z < r := Iff.rfl

/-- `‖Complex.mobiusInvolution a z‖` agrees with `TauCeti.pseudoHyperbolicExpr a z`. -/
theorem norm_mobiusInvolution_eq_pseudoHyperbolicExpr (a z : ℂ) :
    ‖Complex.mobiusInvolution a z‖ = TauCeti.pseudoHyperbolicExpr a z := by
  rw [Complex.mobiusInvolution_def, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div,
    Complex.star_def, Complex.norm_one_sub_conj_mul_comm z a]

/-- Symmetry of the pseudohyperbolic modulus `‖Complex.mobiusInvolution a z‖`. -/
theorem norm_mobiusInvolution_comm (a z : ℂ) :
    ‖Complex.mobiusInvolution a z‖ = ‖Complex.mobiusInvolution z a‖ := by
  rw [norm_mobiusInvolution_eq_pseudoHyperbolicExpr, norm_mobiusInvolution_eq_pseudoHyperbolicExpr,
    TauCeti.pseudoHyperbolicExpr_comm]

/-- Symmetry of pseudohyperbolic disk membership on `ball (0 : ℂ) 1`. -/
theorem mem_bergmanPseudoDisk_comm {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) {ρ : ℝ} :
    z ∈ bergmanPseudoDisk a ρ ↔ a ∈ bergmanPseudoDisk z ρ := by
  simp only [mem_bergmanPseudoDisk_iff, ha, hz, true_and, norm_mobiusInvolution_comm]

/-- On `ball (0 : ℂ) 1`, the Bergman metric disk $D(a, r)$ equals the pseudohyperbolic disk
$E_{\tanh r}(a)$. -/
theorem bergmanDisk_eq_bergmanPseudoDisk {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (r : ℝ) :
    bergmanDisk a r = bergmanPseudoDisk a (Real.tanh r) := by
  ext z; simp only [mem_bergmanDisk_iff, mem_bergmanPseudoDisk_iff]
  refine and_congr_right fun hz ↦ ?_
  rw [TauCeti.hyperbolicDist_def, norm_mobiusInvolution_eq_pseudoHyperbolicExpr]
  nth_rw 1 [← Real.artanh_tanh r]
  exact Real.artanh_lt_artanh_iff (TauCeti.pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one
    (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hz))
    ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩

/-- Pseudohyperbolic disk $E_\rho(a)$ as the Möbius image $\sigma_a(B(0, \rho))$. -/
theorem bergmanPseudoDisk_eq_image_ball {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {ρ : ℝ} (hρ1 : ρ < 1) :
    bergmanPseudoDisk a ρ = Complex.mobiusInvolution a '' ball (0 : ℂ) ρ := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  ext z; constructor
  · rintro ⟨hz_ball, hz_lt⟩
    exact ⟨Complex.mobiusInvolution a z, mem_ball_zero_iff.mpr hz_lt,
      Complex.mobiusInvolution_involutive ha1 (mem_ball_zero_iff.mp hz_ball).le⟩
  · rintro ⟨w, hw, rfl⟩
    have hw_lt : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
    have hw1 : ‖w‖ < 1 := hw_lt.trans hρ1
    refine ⟨Complex.mapsTo_mobiusInvolution_ball ha (mem_ball_zero_iff.mpr hw1), ?_⟩
    rwa [Complex.mobiusInvolution_involutive ha1 hw1.le]

/-- Explicit Euclidean disk characterization of $E_\rho(a)$ for `a ∈ ball (0 : ℂ) 1` and
`0 < ρ < 1`. -/
theorem bergmanPseudoDisk_eq_ball {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    bergmanPseudoDisk a ρ =
      ball (TauCeti.pseudoHyperbolicCenter a ρ) (TauCeti.pseudoHyperbolicRadius a ρ) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hD : 0 < 1 - ρ ^ 2 * ‖a‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith) hρ1.le
  rw [← TauCeti.sep_ball_pseudoHyperbolicExpr_lt_eq_ball ha1 hD hρ1.le]
  ext z
  simp only [mem_bergmanPseudoDisk_iff, mem_ofPred_eq,
    norm_mobiusInvolution_eq_pseudoHyperbolicExpr, TauCeti.pseudoHyperbolicExpr_comm]

/-- Every pseudohyperbolic disk is contained in `ball (0 : ℂ) 1`. -/
theorem bergmanPseudoDisk_subset_ball (a : ℂ) (ρ : ℝ) :
    bergmanPseudoDisk a ρ ⊆ ball (0 : ℂ) 1 := fun _ hz ↦ (mem_bergmanPseudoDisk_iff.mp hz).1

/-- For `a ∈ ball (0 : ℂ) 1`, every pseudohyperbolic disk `bergmanPseudoDisk a ρ` is open. -/
theorem isOpen_bergmanPseudoDisk {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (ρ : ℝ) :
    IsOpen (bergmanPseudoDisk a ρ) :=
  (Complex.differentiableOn_mobiusInvolution
    (mem_ball_zero_iff.mp ha)).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio

/-- Every pseudohyperbolic disk `bergmanPseudoDisk a ρ` is measurable. -/
theorem measurableSet_bergmanPseudoDisk (a : ℂ) (ρ : ℝ) :
    MeasurableSet (bergmanPseudoDisk a ρ) := by
  have hm : Measurable (fun z : ℂ ↦ ‖Complex.mobiusInvolution a z‖) := by
    simp_rw [Complex.mobiusInvolution_def]
    exact (by fun_prop : Measurable fun z : ℂ ↦ (a - z) / (1 - star a * z)).norm
  exact measurableSet_ball.inter (measurableSet_lt hm measurable_const)

/-- Normalized area $|E_\rho(a)| = R_{a,\rho}^2$ of a pseudohyperbolic disk. -/
theorem diskAreaMeasure_real_bergmanPseudoDisk {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Complex.diskAreaMeasure.real (bergmanPseudoDisk a ρ) =
      (TauCeti.pseudoHyperbolicRadius a ρ) ^ 2 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hD : 0 < 1 - ρ ^ 2 * ‖a‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith) hρ1.le
  have hR : 0 < TauCeti.pseudoHyperbolicRadius a ρ :=
    TauCeti.pseudoHyperbolicRadius_pos ha1 hD hρ0
  rw [bergmanPseudoDisk_eq_ball ha hρ0 hρ1, Measure.real, Complex.diskAreaMeasure_def,
    smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
    inter_eq_left.mpr (ball_subset_closedBall.trans
      (TauCeti.closedBall_pseudoHyperbolicCenter_subset_ball ha1 hρ0.le hρ1)),
    Complex.volume_ball, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal,
    NNReal.coe_real_pi]
  field_simp [Real.pi_pos.ne']

/-- Positivity of the normalized area of `bergmanPseudoDisk a ρ` for `a ∈ ball (0 : ℂ) 1` and
`0 < ρ < 1`. -/
theorem diskAreaMeasure_real_bergmanPseudoDisk_pos {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < Complex.diskAreaMeasure.real (bergmanPseudoDisk a ρ) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hD : 0 < 1 - ρ ^ 2 * ‖a‖ ^ 2 :=
    TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith) hρ1.le
  rw [diskAreaMeasure_real_bergmanPseudoDisk ha hρ0 hρ1]
  exact sq_pos_of_pos (TauCeti.pseudoHyperbolicRadius_pos ha1 hD hρ0)

end Disks

/-! ### 3. Local Bergman-Disk Average Operator -/

section DiskAverages

/-- Pointwise local pseudohyperbolic disk average $M_\rho \varphi(a)$ extended by `0` outside
`ball (0 : ℂ) 1`. -/
def bergmanDiskAvgFun (ρ : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (a : ℂ) : ℂ :=
  (ball (0 : ℂ) 1).indicator
    (fun w ↦ ((Complex.diskAreaMeasure.real (bergmanPseudoDisk w ρ))⁻¹ : ℂ) *
      ∫ z in bergmanPseudoDisk w ρ, φ z ∂Complex.diskAreaMeasure) a

theorem bergmanDiskAvgFun_def (ρ : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (a : ℂ) :
    bergmanDiskAvgFun ρ φ a = (ball (0 : ℂ) 1).indicator
      (fun w ↦ ((Complex.diskAreaMeasure.real (bergmanPseudoDisk w ρ))⁻¹ : ℂ) *
        ∫ z in bergmanPseudoDisk w ρ, φ z ∂Complex.diskAreaMeasure) a := rfl

@[simp, grind =]
theorem bergmanDiskAvgFun_apply_of_mem (ρ : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    bergmanDiskAvgFun ρ φ a =
      ((Complex.diskAreaMeasure.real (bergmanPseudoDisk a ρ))⁻¹ : ℂ) *
        ∫ z in bergmanPseudoDisk a ρ, φ z ∂Complex.diskAreaMeasure := indicator_of_mem ha _

@[grind =]
theorem bergmanDiskAvgFun_apply_of_notMem (ρ : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ}
    (ha : a ∉ ball (0 : ℂ) 1) : bergmanDiskAvgFun ρ φ a = 0 := indicator_of_notMem ha _

/-- Pointwise local Bergman metric disk average extended by `0` outside `ball (0 : ℂ) 1`. -/
def bergmanMetricAvgFun (r : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (a : ℂ) : ℂ :=
  (ball (0 : ℂ) 1).indicator
    (fun w ↦ ((Complex.diskAreaMeasure.real (bergmanDisk w r))⁻¹ : ℂ) *
      ∫ z in bergmanDisk w r, φ z ∂Complex.diskAreaMeasure) a

theorem bergmanMetricAvgFun_def (r : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (a : ℂ) :
    bergmanMetricAvgFun r φ a = (ball (0 : ℂ) 1).indicator
      (fun w ↦ ((Complex.diskAreaMeasure.real (bergmanDisk w r))⁻¹ : ℂ) *
        ∫ z in bergmanDisk w r, φ z ∂Complex.diskAreaMeasure) a := rfl

@[simp, grind =]
theorem bergmanMetricAvgFun_apply_of_mem (r : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    bergmanMetricAvgFun r φ a =
      ((Complex.diskAreaMeasure.real (bergmanDisk a r))⁻¹ : ℂ) *
        ∫ z in bergmanDisk a r, φ z ∂Complex.diskAreaMeasure := indicator_of_mem ha _

@[grind =]
theorem bergmanMetricAvgFun_apply_of_notMem (r : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ}
    (ha : a ∉ ball (0 : ℂ) 1) : bergmanMetricAvgFun r φ a = 0 := indicator_of_notMem ha _

/-- Identification of the metric-disk average with the pseudohyperbolic-disk average at radius
`Real.tanh r`. -/
theorem bergmanMetricAvgFun_eq_bergmanDiskAvgFun (r : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    bergmanMetricAvgFun r φ a = bergmanDiskAvgFun (Real.tanh r) φ a := by
  rw [bergmanMetricAvgFun_apply_of_mem r φ ha, bergmanDiskAvgFun_apply_of_mem _ φ ha,
    bergmanDisk_eq_bergmanPseudoDisk ha r]

private lemma norm_inv_measureReal_mul_setIntegral_le (φ : Lp ℂ ∞ Complex.diskAreaMeasure)
    {s : Set ℂ} (hs_pos : 0 < Complex.diskAreaMeasure.real s) :
    ‖((Complex.diskAreaMeasure.real s)⁻¹ : ℂ) *
      ∫ z in s, φ z ∂Complex.diskAreaMeasure‖ ≤ ‖φ‖ := by
  have hle : ∫ z in s, ‖φ z‖ ∂Complex.diskAreaMeasure ≤ Complex.diskAreaMeasure.real s * ‖φ‖ :=
    (setIntegral_mono_ae ((Lp.memLp φ).integrable le_top).norm.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _)) (Lp.ae_norm_le_norm_top φ)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hs_pos.le]
  calc (Complex.diskAreaMeasure.real s)⁻¹ * ‖∫ z in s, φ z ∂Complex.diskAreaMeasure‖
      ≤ (Complex.diskAreaMeasure.real s)⁻¹ * ∫ z in s, ‖φ z‖ ∂Complex.diskAreaMeasure :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hs_pos.le)
    _ ≤ (Complex.diskAreaMeasure.real s)⁻¹ * (Complex.diskAreaMeasure.real s * ‖φ‖) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs_pos.le)
    _ = ‖φ‖ := inv_mul_cancel_left₀ hs_pos.ne' ‖φ‖

/-- Pointwise $L^\infty$ bound `‖bergmanDiskAvgFun ρ φ a‖ ≤ ‖φ‖` for `0 < ρ < 1`. -/
theorem norm_bergmanDiskAvgFun_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (a : ℂ) :
    ‖bergmanDiskAvgFun ρ φ a‖ ≤ ‖φ‖ := by
  by_cases ha : a ∈ ball (0 : ℂ) 1
  · rw [bergmanDiskAvgFun_apply_of_mem ρ φ ha]
    exact norm_inv_measureReal_mul_setIntegral_le φ
      (diskAreaMeasure_real_bergmanPseudoDisk_pos ha hρ0 hρ1)
  · rw [bergmanDiskAvgFun_apply_of_notMem ρ φ ha, norm_zero]; exact norm_nonneg φ

/-- Strong measurability of `a ↦ bergmanDiskAvgFun ρ φ a` via Tonelli on the product disk. -/
theorem stronglyMeasurable_bergmanDiskAvgFun (ρ : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    StronglyMeasurable (bergmanDiskAvgFun ρ φ) := by
  let S : Set (ℂ × ℂ) :=
    (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ∩
      {p : ℂ × ℂ | ‖Complex.mobiusInvolution p.2 p.1‖ < ρ}
  have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ ‖Complex.mobiusInvolution p.2 p.1‖)
      (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) := by
    simp_rw [Complex.mobiusInvolution_def]
    exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ↦
        Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp hp.2)
          (mem_ball_zero_iff.mp hp.1).le).norm
  have hS_meas : MeasurableSet S :=
    (hcont.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) isOpen_Iio).measurableSet
  let num : ℂ → ℂ := fun a ↦ ∫ z, S.indicator (fun p : ℂ × ℂ ↦ φ p.1) (z, a)
    ∂Complex.diskAreaMeasure
  let den : ℂ → ℝ := fun a ↦ ∫ z, S.indicator (fun _ : ℂ × ℂ ↦ (1 : ℝ)) (z, a)
    ∂Complex.diskAreaMeasure
  have hnum_sm : StronglyMeasurable num :=
    (((Lp.stronglyMeasurable φ).comp_measurable measurable_fst).indicator
      hS_meas).integral_prod_left'
  have hden_sm : StronglyMeasurable den :=
    (stronglyMeasurable_const.indicator hS_meas).integral_prod_left'
  have hinv_sm : StronglyMeasurable (fun a : ℂ ↦ (((den a)⁻¹ : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp hden_sm.measurable.inv).stronglyMeasurable
  have heq : bergmanDiskAvgFun ρ φ = fun a ↦ (((den a)⁻¹ : ℝ) : ℂ) * num a := by
    ext a; by_cases ha : a ∈ ball (0 : ℂ) 1
    · have hslice_ind : ∀ (E : Type) [NormedAddCommGroup E] (F : ℂ → E),
          (fun z ↦ S.indicator (fun p : ℂ × ℂ ↦ F p.1) (z, a)) =
            (bergmanPseudoDisk a ρ).indicator F := fun _ _ F ↦ funext fun z ↦ by
        by_cases hz : z ∈ bergmanPseudoDisk a ρ
        · rw [indicator_of_mem (⟨⟨hz.1, ha⟩, hz.2⟩ : (z, a) ∈ S), indicator_of_mem hz]
        · rw [indicator_of_notMem (fun (h : (z, a) ∈ S) ↦ hz ⟨h.1.1, h.2⟩), indicator_of_notMem hz]
      have hnum_eq : num a = ∫ z in bergmanPseudoDisk a ρ, φ z ∂Complex.diskAreaMeasure := by
        dsimp only [num]
        rw [hslice_ind ℂ (fun z ↦ φ z), integral_indicator (measurableSet_bergmanPseudoDisk a ρ)]
      have hden_eq : den a = Complex.diskAreaMeasure.real (bergmanPseudoDisk a ρ) := by
        dsimp only [den]
        rw [hslice_ind ℝ (fun _ ↦ 1), integral_indicator (measurableSet_bergmanPseudoDisk a ρ),
          setIntegral_const, smul_eq_mul, mul_one]
      rw [bergmanDiskAvgFun_apply_of_mem ρ φ ha, hnum_eq, hden_eq, Complex.ofReal_inv]
    · have hnum_zero : num a = 0 := by
        dsimp only [num]; simp_rw [indicator_of_notMem (fun (hz : (_, a) ∈ S) ↦ ha hz.1.2),
          integral_zero]
      rw [bergmanDiskAvgFun_apply_of_notMem ρ φ ha, hnum_zero, mul_zero]
  rw [heq]; exact hinv_sm.mul hnum_sm

/-- Membership of `bergmanDiskAvgFun ρ φ` in $L^\infty(\mathbb{D}, \mathrm{d}A)$. -/
theorem memLp_bergmanDiskAvgFun {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    MemLp (bergmanDiskAvgFun ρ φ) ∞ Complex.diskAreaMeasure :=
  MemLp.of_bound (stronglyMeasurable_bergmanDiskAvgFun ρ φ).aestronglyMeasurable ‖φ‖
    (Eventually.of_forall (norm_bergmanDiskAvgFun_le hρ0 hρ1 φ))

/-- Local Bergman-disk averaging operator $M_\rho \varphi$ in $L^\infty(\mathbb{D}, \mathrm{d}A)$
for `0 < ρ < 1`. -/
def bergmanDiskAvg (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) : Lp ℂ ∞ Complex.diskAreaMeasure :=
  (memLp_bergmanDiskAvgFun hρ0 hρ1 φ).toLp (bergmanDiskAvgFun ρ φ)

theorem bergmanDiskAvg_def (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    bergmanDiskAvg ρ hρ0 hρ1 φ = (memLp_bergmanDiskAvgFun hρ0 hρ1 φ).toLp (bergmanDiskAvgFun ρ φ) :=
  rfl

/-- Almost-everywhere equality between `bergmanDiskAvg ρ hρ0 hρ1 φ` and `bergmanDiskAvgFun ρ φ`. -/
theorem bergmanDiskAvg_coeFn_ae (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    (bergmanDiskAvg ρ hρ0 hρ1 φ : ℂ → ℂ) =ᵐ[Complex.diskAreaMeasure] bergmanDiskAvgFun ρ φ :=
  (memLp_bergmanDiskAvgFun hρ0 hρ1 φ).coeFn_toLp

/-- $L^\infty$ contractivity `‖bergmanDiskAvg ρ hρ0 hρ1 φ‖ ≤ ‖φ‖`. -/
theorem norm_bergmanDiskAvg_le (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    ‖bergmanDiskAvg ρ hρ0 hρ1 φ‖ ≤ ‖φ‖ := by
  refine Lp.norm_top_le_of_ae_bound (norm_nonneg φ) ?_
  filter_upwards [bergmanDiskAvg_coeFn_ae ρ hρ0 hρ1 φ] with a ha
  rw [ha]; exact norm_bergmanDiskAvgFun_le hρ0 hρ1 φ a

end DiskAverages

/-! ### 4. Carleson Boxes and Averages -/

section CarlesonBoxes

/-- Open Carleson box $S(\theta, h) = \{s e^{it} : 1 - h < s < 1,\, |t - \theta| < h\}$. -/
def carlesonBox (θ h : ℝ) : Set ℂ :=
  {z : ℂ | ∃ s ∈ Ioo (1 - h) 1, ∃ t ∈ Ioo (θ - h) (θ + h),
    z = (s : ℂ) * Complex.exp (t * Complex.I)}

theorem carlesonBox_def (θ h : ℝ) : carlesonBox θ h =
    {z : ℂ | ∃ s ∈ Ioo (1 - h) 1, ∃ t ∈ Ioo (θ - h) (θ + h),
      z = (s : ℂ) * Complex.exp (t * Complex.I)} := rfl

@[simp, grind =]
theorem mem_carlesonBox_iff {θ h : ℝ} {z : ℂ} :
    z ∈ carlesonBox θ h ↔ ∃ s ∈ Ioo (1 - h) 1, ∃ t ∈ Ioo (θ - h) (θ + h),
      z = (s : ℂ) * Complex.exp (t * Complex.I) := Iff.rfl

/-- For `h < 1`, the Carleson box `carlesonBox θ h` is contained in `ball (0 : ℂ) 1`. -/
theorem carlesonBox_subset_ball (θ : ℝ) {h : ℝ} (hh1 : h < 1) :
    carlesonBox θ h ⊆ ball (0 : ℂ) 1 := by
  rintro z ⟨s, hs, t, _, rfl⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (by linarith [hs.1]),
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hs.2

/-- $2\pi$-periodicity of Carleson boxes in the angular parameter `θ`. -/
theorem carlesonBox_periodic (θ h : ℝ) (k : ℤ) :
    carlesonBox (θ + 2 * Real.pi * k) h = carlesonBox θ h := by
  have hexp (t : ℝ) (m : ℤ) :
      Complex.exp (((t + 2 * Real.pi * m : ℝ) : ℂ) * Complex.I) = Complex.exp (t * Complex.I) := by
    rw [show ((t + 2 * Real.pi * m : ℝ) : ℂ) * Complex.I = (t : ℂ) * Complex.I +
      (m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  ext z; constructor <;> rintro ⟨s, hs, t, ht, rfl⟩
  · exact ⟨s, hs, t - 2 * Real.pi * k, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
      simpa [sub_add_cancel] using congrArg ((s : ℂ) * ·) (hexp (t - 2 * Real.pi * k) k)⟩
  · exact ⟨s, hs, t + 2 * Real.pi * k, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      congrArg ((s : ℂ) * ·) (hexp t k).symm⟩

/-- Every Carleson box `carlesonBox θ h` is the rotation of `carlesonBox 0 h` by $e^{i\theta}$. -/
theorem carlesonBox_eq_image_zero (θ h : ℝ) :
    carlesonBox θ h = (fun z ↦ Complex.exp (θ * Complex.I) * z) '' carlesonBox 0 h := by
  ext z; constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨(s : ℂ) * Complex.exp ((t - θ : ℝ) * Complex.I),
      ⟨s, hs, t - θ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩,
      by dsimp only; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring⟩
  · rintro ⟨w, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨s, hs, θ + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by dsimp only; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring⟩

/-- Polar-coordinate representation of `carlesonBox 0 h`. -/
theorem carlesonBox_zero_eq_polarCoord (h : ℝ) :
    carlesonBox 0 h = Complex.polarCoord.symm '' (Ioo (1 - h) 1 ×ˢ Ioo (-h) h) := by
  ext z; simp only [mem_carlesonBox_iff, zero_sub, zero_add, mem_image, mem_prod, Prod.exists]
  exact ⟨fun ⟨s, hs, t, ht, h⟩ ↦ ⟨s, t, ⟨hs, ht⟩, by
      simp [h, Complex.polarCoord_symm_apply, Complex.exp_mul_I]⟩,
    fun ⟨s, t, ⟨hs, ht⟩, h⟩ ↦ ⟨s, hs, t, ht, by
      simp [← h, Complex.polarCoord_symm_apply, Complex.exp_mul_I]⟩⟩

private lemma carlesonRect_subset_polarCoord_target {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    Ioo (1 - h) 1 ×ˢ Ioo (-h) h ⊆ Complex.polarCoord.target := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  have hpi : 1 < Real.pi := by linarith [Real.two_le_pi]
  exact ⟨mem_Ioi.mpr (by linarith [hs.1]), by linarith [ht.1], by linarith [ht.2]⟩

private def rotateLIE (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := Complex.exp (θ * Complex.I) * z
  invFun z := Complex.exp (-(θ * Complex.I)) * z
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by dsimp only; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, one_mul]
  right_inv z := by dsimp only; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul]
  norm_map' z := by change ‖Complex.exp (θ * Complex.I) * z‖ = ‖z‖; rw [norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- For `0 < h < 1`, the Carleson box `carlesonBox θ h` is open. -/
theorem isOpen_carlesonBox (θ : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    IsOpen (carlesonBox θ h) := by
  have h0_open : IsOpen (carlesonBox 0 h) := by
    rw [carlesonBox_zero_eq_polarCoord h]
    exact Complex.polarCoord.isOpen_image_symm_of_subset_target (isOpen_Ioo.prod isOpen_Ioo)
      (carlesonRect_subset_polarCoord_target hh0 hh1)
  rw [carlesonBox_eq_image_zero]
  exact (rotateLIE θ).toHomeomorph.isOpenMap _ h0_open

/-- For `0 < h < 1`, the Carleson box `carlesonBox θ h` is measurable. -/
theorem measurableSet_carlesonBox (θ : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    MeasurableSet (carlesonBox θ h) := (isOpen_carlesonBox θ hh0 hh1).measurableSet

/-- Exact normalized area formula $|S(\theta, h)| = \frac{2h^2}{\pi}(1 - \frac{h}{2})$ for
`0 < h < 1`. -/
theorem diskAreaMeasure_real_carlesonBox (θ : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    Complex.diskAreaMeasure.real (carlesonBox θ h) = 2 * h ^ 2 * (1 - h / 2) / Real.pi := by
  have hmeas0 : MeasurableSet (carlesonBox 0 h) := measurableSet_carlesonBox 0 hh0 hh1
  have hmeasθ : MeasurableSet (carlesonBox θ h) := measurableSet_carlesonBox θ hh0 hh1
  have hvol_rot : volume (carlesonBox θ h) = volume (carlesonBox 0 h) := by
    rw [carlesonBox_eq_image_zero,
      show (fun z ↦ Complex.exp (θ * Complex.I) * z) = (rotateLIE θ).toEquiv from rfl,
      (rotateLIE θ).toEquiv.image_eq_preimage_symm]
    exact (rotateLIE θ).symm.measurePreserving.measure_preimage hmeas0.nullMeasurableSet
  have hvol0 : volume.real (carlesonBox 0 h) = 2 * h ^ 2 * (1 - h / 2) := by
    let R : Set (ℝ × ℝ) := Ioo (1 - h) 1 ×ˢ Ioo (-h) h
    have hR_sub : R ⊆ Complex.polarCoord.target := carlesonRect_subset_polarCoord_target hh0 hh1
    have hind : ∫ p : ℂ, (carlesonBox 0 h).indicator (fun _ ↦ (1 : ℝ)) p =
        volume.real (carlesonBox 0 h) := by
      rw [integral_indicator hmeas0, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hind, ← Complex.integral_comp_polarCoord_symm]
    have hcongr : ∀ p ∈ polarCoord.target,
        p.1 • (carlesonBox 0 h).indicator (fun _ ↦ (1 : ℝ)) (Complex.polarCoord.symm p) =
          R.indicator (fun q : ℝ × ℝ ↦ q.1) p := fun p hp ↦ by
      rw [carlesonBox_zero_eq_polarCoord h]
      by_cases hpR : p ∈ R
      · have hp_im : Complex.polarCoord.symm p ∈ Complex.polarCoord.symm '' R := ⟨p, hpR, rfl⟩
        rw [indicator_of_mem hp_im, indicator_of_mem hpR, smul_eq_mul, mul_one]
      · have hnim : Complex.polarCoord.symm p ∉ Complex.polarCoord.symm '' R := by
          rintro ⟨q, hqR, hqp⟩
          exact hpR (Complex.polarCoord.symm.injOn (hR_sub hqR) hp hqp ▸ hqR)
        rw [indicator_of_notMem hnim, indicator_of_notMem hpR, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_right.mpr (show Ioo (1 - h) 1 ×ˢ Ioo (-h) h ⊆ polarCoord.target from hR_sub)]
    have hint_R : IntegrableOn (fun q : ℝ × ℝ ↦ q.1) R volume :=
      (continuous_fst.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_R]
    have hinner : ∀ s ∈ Ioo (1 - h) 1, ∫ _t in Ioo (-h) h, s = 2 * h * s := fun s _ ↦ by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : 1 - h ≤ 1),
      intervalIntegral.integral_const_mul, integral_id]; ring
  rw [Measure.real, Complex.diskAreaMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hmeasθ, inter_eq_left.mpr (carlesonBox_subset_ball θ hh1),
    hvol_rot, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ← Measure.real, hvol0]; ring

/-- Positivity of `Complex.diskAreaMeasure.real (carlesonBox θ h)` for `0 < h < 1`. -/
theorem diskAreaMeasure_real_carlesonBox_pos (θ : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    0 < Complex.diskAreaMeasure.real (carlesonBox θ h) := by
  rw [diskAreaMeasure_real_carlesonBox θ hh0 hh1]
  have h1mh : 0 < 1 - h / 2 := by linarith
  positivity

/-- Two-sided area bounds $h^2 / \pi \le |S(\theta, h)| \le 2h^2 / \pi$ for `0 < h < 1`. -/
theorem diskAreaMeasure_real_carlesonBox_bounds (θ : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    h ^ 2 / Real.pi ≤ Complex.diskAreaMeasure.real (carlesonBox θ h) ∧
      Complex.diskAreaMeasure.real (carlesonBox θ h) ≤ 2 * h ^ 2 / Real.pi := by
  rw [diskAreaMeasure_real_carlesonBox θ hh0 hh1]
  have hnn : 0 ≤ h ^ 2 / Real.pi := by positivity
  have h1 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2 * (1 - h / 2)) hnn
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * (1 - h / 2) ≤ 2) hnn
  have ha : 2 * (1 - h / 2) * (h ^ 2 / Real.pi) = 2 * h ^ 2 * (1 - h / 2) / Real.pi := by ring
  have hb : 2 * (h ^ 2 / Real.pi) = 2 * h ^ 2 / Real.pi := by ring
  exact ⟨by linarith, by linarith⟩

/-- Carleson box average
$C_h\varphi(\theta) = \frac{1}{|S(\theta, h)|}\int_{S(\theta, h)} \varphi\,\mathrm{d}A$. -/
def carlesonBoxAvg (h : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (θ : ℝ) : ℂ :=
  ((Complex.diskAreaMeasure.real (carlesonBox θ h))⁻¹ : ℂ) *
    ∫ z in carlesonBox θ h, φ z ∂Complex.diskAreaMeasure

theorem carlesonBoxAvg_def (h : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (θ : ℝ) :
    carlesonBoxAvg h φ θ = ((Complex.diskAreaMeasure.real (carlesonBox θ h))⁻¹ : ℂ) *
      ∫ z in carlesonBox θ h, φ z ∂Complex.diskAreaMeasure := rfl

/-- $2\pi$-periodicity of `carlesonBoxAvg h φ` in `θ`. -/
theorem carlesonBoxAvg_periodic (h : ℝ) (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (θ : ℝ) (k : ℤ) :
    carlesonBoxAvg h φ (θ + 2 * Real.pi * k) = carlesonBoxAvg h φ θ := by
  simp only [carlesonBoxAvg_def, carlesonBox_periodic]

/-- Uniform bound `‖carlesonBoxAvg h φ θ‖ ≤ ‖φ‖` for `0 < h < 1`. -/
theorem norm_carlesonBoxAvg_le {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (θ : ℝ) : ‖carlesonBoxAvg h φ θ‖ ≤ ‖φ‖ :=
  norm_inv_measureReal_mul_setIntegral_le φ (diskAreaMeasure_real_carlesonBox_pos θ hh0 hh1)

/-- Boundedness of the range of `θ ↦ ‖carlesonBoxAvg h φ θ‖` for `0 < h < 1`. -/
theorem bddAbove_range_norm_carlesonBoxAvg {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (φ : Lp ℂ ∞ Complex.diskAreaMeasure) :
    BddAbove (Set.range fun θ : ℝ ↦ ‖carlesonBoxAvg h φ θ‖) :=
  ⟨‖φ‖, by rintro _ ⟨θ, rfl⟩; exact norm_carlesonBoxAvg_le hh0 hh1 φ θ⟩

end CarlesonBoxes

/-! ### 5. Berezin Transform -/

section BerezinTransform

/-- Berezin transform $\widetilde{\varphi}(a) = \langle T_\varphi k_a, k_a \rangle$ on
`ball (0 : ℂ) 1`, extended by `0` outside. -/
def berezinTransform (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (a : ℂ) : ℂ :=
  @dite _ (a ∈ ball (0 : ℂ) 1) (Classical.propDecidable _)
    (fun ha ↦ ⟪Complex.DiskBergmanSpace.normedBergmanKernel a ha,
      Complex.DiskBergmanSpace.bergmanToeplitz φ
        (Complex.DiskBergmanSpace.normedBergmanKernel a ha)⟫_ℂ)
    (fun _ ↦ 0)

theorem berezinTransform_def (φ : Lp ℂ ∞ Complex.diskAreaMeasure) (a : ℂ) :
    berezinTransform φ a = @dite _ (a ∈ ball (0 : ℂ) 1) (Classical.propDecidable _)
      (fun ha ↦ ⟪Complex.DiskBergmanSpace.normedBergmanKernel a ha,
        Complex.DiskBergmanSpace.bergmanToeplitz φ
          (Complex.DiskBergmanSpace.normedBergmanKernel a ha)⟫_ℂ) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem berezinTransform_apply_of_mem (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    berezinTransform φ a = ⟪Complex.DiskBergmanSpace.normedBergmanKernel a ha,
      Complex.DiskBergmanSpace.bergmanToeplitz φ
        (Complex.DiskBergmanSpace.normedBergmanKernel a ha)⟫_ℂ := by simp [berezinTransform, ha]

@[grind =]
theorem berezinTransform_apply_of_notMem (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ}
    (ha : a ∉ ball (0 : ℂ) 1) : berezinTransform φ a = 0 := by simp [berezinTransform, ha]

/-- Integral formula
$\widetilde{\varphi}(a) = \int_{\mathbb{D}} \varphi(z) |k_a(z)|^2 \,\mathrm{d}A(z)$
for `a ∈ ball (0 : ℂ) 1`. -/
theorem berezinTransform_eq_integral (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    berezinTransform φ a = ∫ z, φ z *
      ((‖Complex.DiskBergmanSpace.normedBergmanKernel a ha z‖ ^ 2 : ℝ) : ℂ)
      ∂Complex.diskAreaMeasure := by
  rw [berezinTransform_apply_of_mem φ ha, Complex.DiskBergmanSpace.inner_bergmanToeplitz_apply]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [mul_assoc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

/-- Closed-form kernel integral formula for `berezinTransform φ a` on `ball (0 : ℂ) 1`. -/
theorem berezinTransform_eq_integral_kernel (φ : Lp ℂ ∞ Complex.diskAreaMeasure) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    berezinTransform φ a =
      ∫ z, φ z * (((1 - ‖a‖ ^ 2) ^ 2 / ‖1 - star a * z‖ ^ 4 : ℝ) : ℂ)
        ∂Complex.diskAreaMeasure := by
  rw [berezinTransform_eq_integral φ ha]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ae_mem_ball_diskAreaMeasure] with z hz
  rw [Complex.DiskBergmanSpace.normedBergmanKernel_apply_of_mem a ha hz, norm_mul, norm_pow,
    norm_inv, Complex.norm_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg a)
      (mem_ball_zero_iff.mp ha).le))]
  congr 2; rw [div_eq_mul_inv]; ring

end BerezinTransform

/-! ### 6. Upper Half-Plane Measure and Euclidean Disks -/

section UpperHalfPlane

/-- The open upper half-plane
$\mathbb{H} = \mathbb{R} \times (0, \infty) \subseteq \mathbb{R}^2$. -/
def upperHalfPlaneSet : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)

theorem upperHalfPlaneSet_def : upperHalfPlaneSet = Set.univ ×ˢ Set.Ioi (0 : ℝ) := rfl

@[simp, grind =]
theorem mem_upperHalfPlaneSet_iff {p : ℝ × ℝ} : p ∈ upperHalfPlaneSet ↔ 0 < p.2 := by
  simp [upperHalfPlaneSet_def]

/-- `upperHalfPlaneSet` is open in `ℝ × ℝ`. -/
theorem isOpen_upperHalfPlaneSet : IsOpen upperHalfPlaneSet := isOpen_univ.prod isOpen_Ioi

/-- `upperHalfPlaneSet` is measurable in `ℝ × ℝ`. -/
theorem measurableSet_upperHalfPlaneSet : MeasurableSet upperHalfPlaneSet :=
  isOpen_upperHalfPlaneSet.measurableSet

/-- Two-dimensional Lebesgue measure restricted to $\mathbb{H} = \mathbb{R} \times (0, \infty)$. -/
def upperHalfPlaneMeasure : Measure (ℝ × ℝ) := volume.restrict upperHalfPlaneSet

theorem upperHalfPlaneMeasure_def : upperHalfPlaneMeasure = volume.restrict upperHalfPlaneSet := rfl

/-- `upperHalfPlaneMeasure` is `σ`-finite. -/
instance instSigmaFiniteUpperHalfPlaneMeasure : SigmaFinite upperHalfPlaneMeasure := by
  rw [upperHalfPlaneMeasure_def]; infer_instance

/-- `upperHalfPlaneMeasure` is separable. -/
instance instIsSeparableUpperHalfPlaneMeasure : IsSeparable upperHalfPlaneMeasure := by
  rw [upperHalfPlaneMeasure_def]; infer_instance

/-- $L^1(\mathbb{H})$ is separable. -/
theorem separableSpace_lp_one_upperHalfPlane :
    TopologicalSpace.SeparableSpace (Lp ℂ 1 upperHalfPlaneMeasure) := by
  have hne : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Euclidean disk $B((x, t), r) = \{(u, v) \in \mathbb{R}^2 : (u - x)^2 + (v - t)^2 < r^2\}$
(distinct from the $L^\infty$ `Metric.ball` of `Prod.dist`). -/
def upperHalfPlaneDisk (x t r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - x) ^ 2 + (p.2 - t) ^ 2 < r ^ 2}

theorem upperHalfPlaneDisk_def (x t r : ℝ) :
    upperHalfPlaneDisk x t r = {p : ℝ × ℝ | (p.1 - x) ^ 2 + (p.2 - t) ^ 2 < r ^ 2} := rfl

@[simp, grind =]
theorem mem_upperHalfPlaneDisk_iff {x t r : ℝ} {p : ℝ × ℝ} :
    p ∈ upperHalfPlaneDisk x t r ↔ (p.1 - x) ^ 2 + (p.2 - t) ^ 2 < r ^ 2 := Iff.rfl

/-- Every Euclidean disk `upperHalfPlaneDisk x t r` is open in `ℝ × ℝ`. -/
theorem isOpen_upperHalfPlaneDisk (x t r : ℝ) : IsOpen (upperHalfPlaneDisk x t r) :=
  isOpen_lt (by fun_prop) continuous_const

/-- Every Euclidean disk `upperHalfPlaneDisk x t r` is measurable in `ℝ × ℝ`. -/
theorem measurableSet_upperHalfPlaneDisk (x t r : ℝ) :
    MeasurableSet (upperHalfPlaneDisk x t r) := (isOpen_upperHalfPlaneDisk x t r).measurableSet

/-- For `0 < t` and `0 ≤ r ≤ t`, `upperHalfPlaneDisk x t r` lies in `upperHalfPlaneSet`. -/
theorem upperHalfPlaneDisk_subset_upperHalfPlane {x t r : ℝ} (ht : 0 < t) (hr0 : 0 ≤ r)
    (hrt : r ≤ t) : upperHalfPlaneDisk x t r ⊆ upperHalfPlaneSet := by
  intro p hp
  rw [mem_upperHalfPlaneDisk_iff] at hp
  have hr2 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr0 hrt 2
  rw [mem_upperHalfPlaneSet_iff]; by_contra hp0
  have hp2 : p.2 ≤ 0 := by simpa using hp0
  nlinarith [sq_nonneg (p.1 - x)]

/-- Euclidean area $\pi r^2$ of `upperHalfPlaneDisk x t r` in `upperHalfPlaneMeasure` for
`0 < t` and `0 ≤ r ≤ t`. -/
theorem upperHalfPlaneMeasure_real_disk {x t r : ℝ} (ht : 0 < t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    upperHalfPlaneMeasure.real (upperHalfPlaneDisk x t r) = Real.pi * r ^ 2 := by
  let c : ℂ := Complex.measurableEquivRealProd.symm (x, t)
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball c r =
      upperHalfPlaneDisk x t r := by
    ext p; rw [mem_preimage, mem_ball_iff_norm, mem_upperHalfPlaneDisk_iff]
    have hnormSq : ‖Complex.measurableEquivRealProd.symm p - c‖ ^ 2 =
        (p.1 - x) ^ 2 + (p.2 - t) ^ 2 := by
      simp only [c, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.measurableEquivRealProd_symm_apply]; ring
    exact ⟨fun h ↦ hnormSq ▸ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
      fun h ↦ (sq_lt_sq₀ (norm_nonneg _) hr0).mp (hnormSq.symm ▸ h)⟩
  have hvol : volume (upperHalfPlaneDisk x t r) = ENNReal.ofReal r ^ 2 * NNReal.pi := by
    rw [← hpre, Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      measurableSet_ball.nullMeasurableSet, Complex.volume_ball]
  rw [Measure.real, upperHalfPlaneMeasure_def,
    Measure.restrict_apply (measurableSet_upperHalfPlaneDisk x t r),
    inter_eq_left.mpr (upperHalfPlaneDisk_subset_upperHalfPlane ht hr0 hrt), hvol,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0, ENNReal.coe_toReal,
    NNReal.coe_real_pi]; ring

end UpperHalfPlane

end Papers.arxiv_2609_24614
