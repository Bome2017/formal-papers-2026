module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Nithin V Sabu, Abhishek
   K. Gupta, "Modeling and Analysis of Sensing Assisted UAV Networks for Urban Vehicular
   Communications", arXiv:2606.28940 (v1), https://arxiv.org/abs/2606.28940. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_28940/README.md.
-/

public import PaperLib.Probability.StochasticGeometry.BooleanModel
public import Papers.arxiv_2606_28940.SystemModel

/-!
# Sensing Zones, Boolean Model, Euclidean Geometry, and Downlink SINR Primitives

This module formalizes Sections II.F–II.G (Definitions 5–8) of `arXiv:2606.28940v1`:

1. **Planar Euclidean distance & sensing zones (Definitions 5–6)**:
   exact Euclidean planar distance `euclidDist2D` on `ℝ × ℝ` (distinct from Mathlib's `L∞` sup
   norm on `ℝ × ℝ`), instantaneous polar and Cartesian sensing zones, closedness, measurability,
   boundedness, compactness, convexity, polar–Cartesian equivalence, Boolean sensing region bridged
   to `ProbabilityTheory.germGrainSet`, and full-scan sensing disk
   $\mathcal{S}_{\mathrm{f}} = \mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$.
2. **Communication model (Definitions 7–8)**:
   downlink directional gain, SINR threshold equivalence, UAV activation probability
   $\mathrm{p_a}$, downlink per-vehicle rate $\mathcal{R} = (B / L)\log_2(1 + \mathrm{SINR})$,
   rate-threshold inversion, and typical rate coverage.

## Main declarations

- `Papers.arxiv_2606_28940.euclidDist2D`:
  true planar $L^2$ Euclidean distance on `ℝ × ℝ`.
- `Papers.arxiv_2606_28940.polarSectorSet`, `Papers.arxiv_2606_28940.uavSensingZone`,
  `Papers.arxiv_2606_28940.cartesianSectorRegion`, `Papers.arxiv_2606_28940.closedDisk2D`,
  `Papers.arxiv_2606_28940.convex_cartesianSectorRegion`,
  `Papers.arxiv_2606_28940.isCompact_cartesianSectorRegion`,
  `Papers.arxiv_2606_28940.isCompact_closedDisk2D`,
  `Papers.arxiv_2606_28940.polarToCartesian_mem_cartesianSectorRegion_iff`,
  `Papers.arxiv_2606_28940.booleanSensingRegion`,
  `Papers.arxiv_2606_28940.fullScanPolarRegion`:
  Definitions 5 and 6.
- `Papers.arxiv_2606_28940.commGain`, `Papers.arxiv_2606_28940.downlinkSINR`,
  `Papers.arxiv_2606_28940.uavActivationProbFromVoid`, `Papers.arxiv_2606_28940.downlinkRate`,
  `Papers.arxiv_2606_28940.rateThresholdSINR`,
  `Papers.arxiv_2606_28940.downlinkRate_gt_iff_sinr_gt`,
  `Papers.arxiv_2606_28940.typicalRateCoverage`:
  Definitions 7 and 8 and rate-coverage primitives.

## Source correspondence

- `uav_isac_f.tex` (`arXiv:2606.28940v1`):
  Section II, lines 440–644 (eqs. (13)–(26), Definitions 5–8), line 1015, Appendix E
  (`\label{proof}`,
  eq. (49), line 1968), and Appendix F (`\label{rcproof}`, line 2015).

## Formalization Notes

None in Section II.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28940

/-! ### Section II.F: Planar Euclidean distance and sensing zones -/

/-- True planar $L^2$ Euclidean distance $\|p - q\|_2 = \sqrt{(p_1 - q_1)^2 + (p_2 - q_2)^2}$
on `ℝ × ℝ` (distinct from Mathlib's default product `L∞` sup metric). -/
def euclidDist2D (p q : ℝ × ℝ) : ℝ :=
  √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Defining equation for `euclidDist2D`. -/
theorem euclidDist2D_def (p q : ℝ × ℝ) :
    euclidDist2D p q = √((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := (rfl)

/-- `euclidDist2D` is always nonnegative. -/
@[simp]
theorem euclidDist2D_nonneg (p q : ℝ × ℝ) : 0 ≤ euclidDist2D p q :=
  Real.sqrt_nonneg _

/-- `euclidDist2D` is symmetric. -/
theorem euclidDist2D_comm (p q : ℝ × ℝ) : euclidDist2D p q = euclidDist2D q p := by
  simp only [euclidDist2D_def]
  congr 1
  ring

/-- `euclidDist2D` to the origin. -/
@[simp, grind =]
theorem euclidDist2D_zero (p : ℝ × ℝ) : euclidDist2D p (0, 0) = √(p.1 ^ 2 + p.2 ^ 2) := by
  simp [euclidDist2D_def]

/-- Squared planar Euclidean distance. -/
@[simp, grind =]
theorem sq_euclidDist2D (p q : ℝ × ℝ) :
    euclidDist2D p q ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `euclidDist2D` is translation-invariant. -/
@[simp]
theorem euclidDist2D_add_left (x p q : ℝ × ℝ) :
    euclidDist2D (x + p) (x + q) = euclidDist2D p q := by
  simp only [euclidDist2D_def, Prod.fst_add, Prod.snd_add]
  congr 1
  ring

/-- Continuity of `euclidDist2D` in the first argument. -/
@[fun_prop]
theorem continuous_euclidDist2D (q : ℝ × ℝ) : Continuous (fun p ↦ euclidDist2D p q) := by
  simp only [euclidDist2D_def]; fun_prop

/-- Measurability of `euclidDist2D` in the first argument. -/
@[fun_prop]
theorem measurable_euclidDist2D (q : ℝ × ℝ) : Measurable (fun p ↦ euclidDist2D p q) :=
  (continuous_euclidDist2D q).measurable

/-- Polar-coordinate representation of the instantaneous sector sensing zone of radius
$r_{\mathrm{s}}$, beamwidth $\gamma$, and boresight $\Theta_{\mathrm{o}}$. -/
def polarSectorSet (rs γ Θo : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ rs ∧ |p.2 - Θo| ≤ γ / 2}

/-- Defining equation for `polarSectorSet`. -/
theorem polarSectorSet_def (rs γ Θo : ℝ) :
    polarSectorSet rs γ Θo = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ rs ∧ |p.2 - Θo| ≤ γ / 2} := (rfl)

@[simp, grind =]
theorem mem_polarSectorSet_iff {rs γ Θo : ℝ} {p : ℝ × ℝ} :
    p ∈ polarSectorSet rs γ Θo ↔ 0 ≤ p.1 ∧ p.1 ≤ rs ∧ |p.2 - Θo| ≤ γ / 2 := Iff.rfl

/-- Instantaneous UAV sensing zone $\mathcal{S}(\Theta_{\mathrm{o}})$: the set of ground
vehicles in $\Psi$ (represented in polar coordinates $(r, \theta)$) falling within distance
$r_{\mathrm{s}}$ and angular offset $\gamma / 2$ of boresight $\Theta_{\mathrm{o}}$. -/
def uavSensingZone (Ψ : Set (ℝ × ℝ)) (rs γ Θo : ℝ) : Set (ℝ × ℝ) :=
  Ψ ∩ polarSectorSet rs γ Θo

/-- Defining equation for `uavSensingZone`. -/
theorem uavSensingZone_def (Ψ : Set (ℝ × ℝ)) (rs γ Θo : ℝ) :
    uavSensingZone Ψ rs γ Θo = Ψ ∩ polarSectorSet rs γ Θo := (rfl)

/-- Cartesian representation of the instantaneous sector sensing region centered at the origin with
boresight $\Theta_{\mathrm{o}} = 0$, radius $r_{\mathrm{s}}$, and beamwidth $\gamma \in (0, \pi)$:
$$\mathcal{S}_{\mathrm{cart}}(r_{\mathrm{s}}, \gamma) =
  \{(x, y) \in \mathbb{R}^2 : x \ge 0,\; x^2 + y^2 \le r_{\mathrm{s}}^2,\;
    |y| \le x \tan(\gamma/2)\}.$$ -/
def cartesianSectorRegion (rs γ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ rs ^ 2 ∧ |p.2| ≤ p.1 * Real.tan (γ / 2)}

/-- Defining equation for `cartesianSectorRegion`. -/
theorem cartesianSectorRegion_def (rs γ : ℝ) :
    cartesianSectorRegion rs γ =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ rs ^ 2 ∧ |p.2| ≤ p.1 * Real.tan (γ / 2)} :=
  (rfl)

@[simp, grind =]
theorem mem_cartesianSectorRegion_iff {rs γ : ℝ} {p : ℝ × ℝ} :
    p ∈ cartesianSectorRegion rs γ ↔
      0 ≤ p.1 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ rs ^ 2 ∧ |p.2| ≤ p.1 * Real.tan (γ / 2) := Iff.rfl

/-- The closed Euclidean disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}}) \subseteq \mathbb{R}^2$
centered at $\mathrm{o}$ with radius $r_{\mathrm{s}}$. -/
def closedDisk2D (o : ℝ × ℝ) (rs : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - o.1) ^ 2 + (p.2 - o.2) ^ 2 ≤ rs ^ 2}

/-- Defining equation for `closedDisk2D`. -/
theorem closedDisk2D_def (o : ℝ × ℝ) (rs : ℝ) :
    closedDisk2D o rs = {p : ℝ × ℝ | (p.1 - o.1) ^ 2 + (p.2 - o.2) ^ 2 ≤ rs ^ 2} := (rfl)

@[simp, grind =]
theorem mem_closedDisk2D_iff {o : ℝ × ℝ} {rs : ℝ} {p : ℝ × ℝ} :
    p ∈ closedDisk2D o rs ↔ (p.1 - o.1) ^ 2 + (p.2 - o.2) ^ 2 ≤ rs ^ 2 := Iff.rfl

/-- Membership in `closedDisk2D o rs` for `0 ≤ rs` via `euclidDist2D`. -/
theorem mem_closedDisk2D_iff_euclidDist2D {o : ℝ × ℝ} {rs : ℝ} (hrs : 0 ≤ rs) {p : ℝ × ℝ} :
    p ∈ closedDisk2D o rs ↔ euclidDist2D p o ≤ rs := by
  rw [mem_closedDisk2D_iff, euclidDist2D_def, Real.sqrt_le_left hrs]

/-- The closed disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_closedDisk2D (o : ℝ × ℝ) (rs : ℝ) : IsClosed (closedDisk2D o rs) :=
  isClosed_le (((continuous_fst.sub continuous_const).pow 2).add
    ((continuous_snd.sub continuous_const).pow 2)) continuous_const

/-- The closed disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$ is measurable. -/
theorem measurableSet_closedDisk2D (o : ℝ × ℝ) (rs : ℝ) : MeasurableSet (closedDisk2D o rs) :=
  (isClosed_closedDisk2D o rs).measurableSet

/-- The closed disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$ is bounded. -/
theorem isBounded_closedDisk2D (o : ℝ × ℝ) (rs : ℝ) : Bornology.IsBounded (closedDisk2D o rs) := by
  refine (Metric.isBounded_closedBall (x := o) (r := |rs|)).subset fun p hp ↦ ?_
  rw [mem_closedDisk2D_iff] at hp
  have h1 : |p.1 - o.1| ≤ |rs| := by
    rw [← sq_le_sq]
    linarith [sq_nonneg (p.2 - o.2), sq_abs rs]
  have h2 : |p.2 - o.2| ≤ |rs| := by
    rw [← sq_le_sq]
    linarith [sq_nonneg (p.1 - o.1), sq_abs rs]
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le h1 h2

/-- The closed disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$ is compact. -/
theorem isCompact_closedDisk2D (o : ℝ × ℝ) (rs : ℝ) : IsCompact (closedDisk2D o rs) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closedDisk2D o rs, isBounded_closedDisk2D o rs⟩

/-- The closed disk $\mathbf{b}_2(\mathrm{o}, r_{\mathrm{s}})$ is convex in $\mathbb{R}^2$. -/
theorem convex_closedDisk2D (o : ℝ × ℝ) (rs : ℝ) : Convex ℝ (closedDisk2D o rs) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_closedDisk2D_iff] at hp hq ⊢
  have h1 : (a • p + b • q).1 - o.1 = a * (p.1 - o.1) + b * (q.1 - o.1) := by
    change a * p.1 + b * q.1 - o.1 = a * (p.1 - o.1) + b * (q.1 - o.1)
    calc a * p.1 + b * q.1 - o.1
        = a * p.1 + b * q.1 - (a + b) * o.1 := by rw [hab, one_mul]
      _ = a * (p.1 - o.1) + b * (q.1 - o.1) := by ring
  have h2 : (a • p + b • q).2 - o.2 = a * (p.2 - o.2) + b * (q.2 - o.2) := by
    change a * p.2 + b * q.2 - o.2 = a * (p.2 - o.2) + b * (q.2 - o.2)
    calc a * p.2 + b * q.2 - o.2
        = a * p.2 + b * q.2 - (a + b) * o.2 := by rw [hab, one_mul]
      _ = a * (p.2 - o.2) + b * (q.2 - o.2) := by ring
  rw [h1, h2]
  have hdiff :
      (a * (p.1 - o.1) + b * (q.1 - o.1)) ^ 2 + (a * (p.2 - o.2) + b * (q.2 - o.2)) ^ 2 ≤
        (a + b) * (a * ((p.1 - o.1) ^ 2 + (p.2 - o.2) ^ 2) +
          b * ((q.1 - o.1) ^ 2 + (q.2 - o.2) ^ 2)) := by
    have hsq : 0 ≤ a * b * (((p.1 - o.1) - (q.1 - o.1)) ^ 2 +
        ((p.2 - o.2) - (q.2 - o.2)) ^ 2) := by positivity
    linarith
  calc (a * (p.1 - o.1) + b * (q.1 - o.1)) ^ 2 + (a * (p.2 - o.2) + b * (q.2 - o.2)) ^ 2
      ≤ (a + b) * (a * ((p.1 - o.1) ^ 2 + (p.2 - o.2) ^ 2) +
          b * ((q.1 - o.1) ^ 2 + (q.2 - o.2) ^ 2)) := hdiff
    _ = a * ((p.1 - o.1) ^ 2 + (p.2 - o.2) ^ 2) +
          b * ((q.1 - o.1) ^ 2 + (q.2 - o.2) ^ 2) := by rw [hab, one_mul]
    _ ≤ a * rs ^ 2 + b * rs ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
          (mul_le_mul_of_nonneg_left hq hb)
    _ = (a + b) * rs ^ 2 := by ring
    _ = rs ^ 2 := by rw [hab, one_mul]

/-- The instantaneous sector sensing region is closed in $\mathbb{R}^2$. -/
theorem isClosed_cartesianSectorRegion (rs γ : ℝ) : IsClosed (cartesianSectorRegion rs γ) := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ rs ^ 2} :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have h3 : IsClosed {p : ℝ × ℝ | |p.2| ≤ p.1 * Real.tan (γ / 2)} :=
    isClosed_le continuous_snd.abs (continuous_fst.mul continuous_const)
  exact h1.inter (h2.inter h3)

/-- The instantaneous sector sensing region is measurable. -/
theorem measurableSet_cartesianSectorRegion (rs γ : ℝ) :
    MeasurableSet (cartesianSectorRegion rs γ) :=
  (isClosed_cartesianSectorRegion rs γ).measurableSet

/-- Every point of `cartesianSectorRegion rs γ` lies in `closedDisk2D (0, 0) rs`. -/
theorem cartesianSectorRegion_subset_closedDisk2D (rs γ : ℝ) :
    cartesianSectorRegion rs γ ⊆ closedDisk2D (0, 0) rs := by
  rintro ⟨x, y⟩ ⟨_, hdisk, _⟩
  simpa [closedDisk2D_def] using hdisk

/-- The instantaneous sector sensing region is bounded. -/
theorem isBounded_cartesianSectorRegion (rs γ : ℝ) :
    Bornology.IsBounded (cartesianSectorRegion rs γ) :=
  (isBounded_closedDisk2D (0, 0) rs).subset (cartesianSectorRegion_subset_closedDisk2D rs γ)

/-- The instantaneous sector sensing region is compact. -/
theorem isCompact_cartesianSectorRegion (rs γ : ℝ) :
    IsCompact (cartesianSectorRegion rs γ) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_cartesianSectorRegion rs γ, isBounded_cartesianSectorRegion rs γ⟩

/-- Convexity of the UAV sensing sector: being the intersection of the closed disk of radius
$r_{\mathrm{s}}$ and the angular sector $\{x \ge 0, |y| \le x \tan(\gamma/2)\}$,
`cartesianSectorRegion rs γ` is convex in $\mathbb{R}^2$. -/
theorem convex_cartesianSectorRegion (rs γ : ℝ) :
    Convex ℝ (cartesianSectorRegion rs γ) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hpd, hpa⟩
  rcases hq with ⟨hq1, hqd, hqa⟩
  refine ⟨add_nonneg (mul_nonneg ha hp1) (mul_nonneg hb hq1), ?_, ?_⟩
  · have hdisk := convex_closedDisk2D (0, 0) rs
      (by simpa [closedDisk2D_def] using hpd)
      (by simpa [closedDisk2D_def] using hqd) ha hb hab
    simpa [closedDisk2D_def] using hdisk
  · dsimp
    calc |a * p.2 + b * q.2|
        ≤ |a * p.2| + |b * q.2| := abs_add_le _ _
      _ = a * |p.2| + b * |q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (p.1 * Real.tan (γ / 2)) + b * (q.1 * Real.tan (γ / 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hpa ha) (mul_le_mul_of_nonneg_left hqa hb)
      _ = (a * p.1 + b * q.1) * Real.tan (γ / 2) := by ring

/-- Convexity of every translated UAV sensing sector $\mathbf{y}_i + \mathcal{S}$. -/
theorem convex_vadd_cartesianSectorRegion (y : ℝ × ℝ) (rs γ : ℝ) :
    Convex ℝ ((fun x ↦ y + x) '' cartesianSectorRegion rs γ) :=
  (convex_cartesianSectorRegion rs γ).translate y

private lemma abs_tan_eq_tan_abs {x : ℝ} (hx : |x| < Real.pi / 2) :
    |Real.tan x| = Real.tan |x| := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
    exact abs_of_nonneg
      (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith [abs_lt.mp hx]))
  · have hx_pos : 0 < -x := neg_pos.mpr h0
    have htan_nonneg : 0 ≤ Real.tan (-x) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx_pos.le (by linarith [abs_lt.mp hx])
    rw [abs_of_neg h0, ← abs_neg (Real.tan x), ← Real.tan_neg x,
      abs_of_nonneg htan_nonneg]

/-- Polar–Cartesian equivalence for the boresight-zero sensing sector:
for $0 \le r_{\mathrm{s}}$, $0 < \gamma < \pi$, $0 < r$, and $\theta \in (-\pi, \pi)$,
$(r\cos\theta, r\sin\theta) \in \mathcal{S}_{\mathrm{cart}}(r_{\mathrm{s}}, \gamma)$ iff
$(r, \theta) \in \mathrm{polarSectorSet}\, r_{\mathrm{s}}\, \gamma\, 0$. -/
theorem polarToCartesian_mem_cartesianSectorRegion_iff {rs γ r θ : ℝ}
    (hrs : 0 ≤ rs) (hγ0 : 0 < γ) (hγπ : γ < Real.pi)
    (hr : 0 < r) (hθlo : -Real.pi < θ) (hθhi : θ < Real.pi) :
    (r * Real.cos θ, r * Real.sin θ) ∈ cartesianSectorRegion rs γ ↔
      (r, θ) ∈ polarSectorSet rs γ 0 := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  have hrad_iff : r ^ 2 ≤ rs ^ 2 ↔ r ≤ rs := by
    constructor <;> intro h <;> nlinarith
  rw [mem_cartesianSectorRegion_iff, mem_polarSectorSet_iff, sub_zero, hsq, hrad_iff]
  dsimp only
  constructor
  · rintro ⟨hx, hrrs, hang⟩
    refine ⟨hr.le, hrrs, ?_⟩
    have hcos : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right hx hr
    have hθ_half : |θ| ≤ Real.pi / 2 := by
      by_contra hlt
      rw [not_le] at hlt
      have hneg : Real.cos θ < 0 := by
        rcases le_or_gt 0 θ with h0 | h0
        · rw [abs_of_nonneg h0] at hlt
          exact Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith)
        · rw [abs_of_neg h0] at hlt
          rw [← Real.cos_neg]
          exact Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith)
      linarith
    rcases hθ_half.eq_or_lt with hpi2 | hpi2_lt
    · have hcos0 : Real.cos θ = 0 := by
        rcases eq_or_eq_neg_of_abs_eq hpi2 with rfl | rfl <;> simp
      rw [hcos0, mul_zero, zero_mul, abs_le] at hang
      have hsin0 : Real.sin θ = 0 :=
        (mul_eq_zero.mp (by linarith : r * Real.sin θ = 0)).resolve_left hr.ne'
      have hsin_sq : Real.sin θ ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq θ
        rw [hcos0] at this
        linarith
      rw [hsin0, zero_pow two_ne_zero] at hsin_sq
      norm_num at hsin_sq
    · have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo (abs_lt.mp hpi2_lt)
      have htan : |Real.tan θ| ≤ Real.tan (γ / 2) := by
        rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos]
        have hang_div : |Real.sin θ| ≤ Real.cos θ * Real.tan (γ / 2) :=
          (mul_le_mul_iff_right₀ hr).mp (by
            simpa [abs_mul, abs_of_pos hr, mul_assoc] using hang)
        linarith
      rw [abs_tan_eq_tan_abs hpi2_lt] at htan
      have habs_lt : |θ| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [abs_nonneg θ, Real.pi_pos], hpi2_lt⟩
      have hγ_lt : γ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith, by linarith⟩
      exact (Real.strictMonoOn_tan.le_iff_le habs_lt hγ_lt).mp htan
  · rintro ⟨_, hrrs, hang⟩
    have hγ_lt : γ / 2 < Real.pi / 2 := by linarith
    have hθ_lt : |θ| < Real.pi / 2 := lt_of_le_of_lt hang hγ_lt
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ_lt)
    have htan : |Real.tan θ| ≤ Real.tan (γ / 2) := by
      rw [abs_tan_eq_tan_abs hθ_lt]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [abs_nonneg θ, Real.pi_pos], hθ_lt⟩
        ⟨by linarith, hγ_lt⟩ hang
    refine ⟨mul_nonneg hr.le hcos_pos.le, hrrs, ?_⟩
    rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos_pos, div_le_iff₀ hcos_pos] at htan
    calc |r * Real.sin θ| = r * |Real.sin θ| := by rw [abs_mul, abs_of_pos hr]
      _ ≤ r * (Real.tan (γ / 2) * Real.cos θ) := mul_le_mul_of_nonneg_left htan hr.le
      _ = r * Real.cos θ * Real.tan (γ / 2) := by ring

/-- Boolean sensing region
$\mathcal{B} = \bigcup_{\mathbf{y} \in \Phi_u} (\mathbf{y} + \mathcal{S}(\Theta_{\mathbf{y}}))$
sensed by all UAVs during the sensing phase. -/
def booleanSensingRegion (Φu : Set (ℝ × ℝ)) (S : (ℝ × ℝ) → Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ y ∈ Φu, (fun x ↦ y + x) '' S y

/-- Defining equation for `booleanSensingRegion`. -/
theorem booleanSensingRegion_def (Φu : Set (ℝ × ℝ)) (S : (ℝ × ℝ) → Set (ℝ × ℝ)) :
    booleanSensingRegion Φu S = ⋃ y ∈ Φu, (fun x ↦ y + x) '' S y := (rfl)

/-- Bridge to `ProbabilityTheory.germGrainSet`: for any measure $\mu$ on $\mathbb{R}^2$,
the Boolean sensing region over $\mathrm{support}(\mu)$ equals `germGrainSet`. -/
theorem booleanSensingRegion_support_eq_germGrainSet (μ : Measure (ℝ × ℝ))
    (S : (ℝ × ℝ) → Set (ℝ × ℝ)) :
    booleanSensingRegion μ.support S =
      ProbabilityTheory.germGrainSet (fun y ↦ (fun x ↦ y + x) '' S y) μ := by
  rw [booleanSensingRegion_def, ProbabilityTheory.germGrainSet_def]

/-- Full-scan sensing region: the union of instantaneous polar sensing zones over a complete
$2\pi$ angular scan. -/
def fullScanPolarRegion (rs γ : ℝ) : Set (ℝ × ℝ) :=
  ⋃ Θo ∈ Ico (0 : ℝ) (2 * Real.pi), polarSectorSet rs γ Θo

/-- Defining equation for `fullScanPolarRegion`. -/
theorem fullScanPolarRegion_def (rs γ : ℝ) :
    fullScanPolarRegion rs γ = ⋃ Θo ∈ Ico (0 : ℝ) (2 * Real.pi), polarSectorSet rs γ Θo := (rfl)

/-- Over $[0, r_{\mathrm{s}}] \times [0, 2\pi)$, the full-scan union of sectors of any nonnegative
beamwidth $\gamma \ge 0$ equals the full polar disk $[0, r_{\mathrm{s}}] \times [0, 2\pi)$. -/
theorem fullScanPolarRegion_inter_eq_polarDisk (rs : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    fullScanPolarRegion rs γ ∩ (Ici (0 : ℝ) ×ˢ Ico (0 : ℝ) (2 * Real.pi)) =
      Icc 0 rs ×ˢ Ico (0 : ℝ) (2 * Real.pi) := by
  ext ⟨r, θ⟩
  simp only [fullScanPolarRegion_def, mem_inter_iff, mem_iUnion, mem_polarSectorSet_iff,
    mem_prod, mem_Ici, mem_Ico, mem_Icc]
  constructor
  · rintro ⟨⟨Θo, _, hr0, hrrs, _⟩, _, hθ⟩
    exact ⟨⟨hr0, hrrs⟩, hθ⟩
  · rintro ⟨⟨hr0, hrrs⟩, hθ⟩
    refine ⟨⟨θ, hθ, hr0, hrrs, ?_⟩, hr0, hθ⟩
    simp [div_nonneg hγ zero_le_two]

/-! ### Section II.G: Communication model, SINR, activation probability, and rate coverage -/

/-- Directional communication antenna gain $G_{\mathrm{c}}(\theta) = G_{\mathrm{c}}\,
\mathbbm{1}(|\theta - \Theta| \le \gamma / 2)$. -/
def commGain (Gc γ Θ θ : ℝ) : ℝ :=
  if |θ - Θ| ≤ γ / 2 then Gc else 0

/-- Defining equation for `commGain`. -/
theorem commGain_def (Gc γ Θ θ : ℝ) :
    commGain Gc γ Θ θ = if |θ - Θ| ≤ γ / 2 then Gc else 0 := (rfl)

@[simp]
theorem commGain_self {Gc γ : ℝ} (hγ : 0 ≤ γ) (Θ : ℝ) : commGain Gc γ Θ Θ = Gc := by
  simp [commGain_def, div_nonneg hγ zero_le_two]

/-- Downlink signal-to-interference-plus-noise ratio:
$$\mathrm{SINR} = \frac{P_{\mathrm{t}} G_{\mathrm{c}} h_{\mathrm{o}} d^{-\alpha} e^{-\kappa_f d}}
  {I + N_0}.$$ -/
def downlinkSINR (Pt Gc ho d α κf I N0 : ℝ) : ℝ :=
  (Pt * Gc * ho * d ^ (-α) * Real.exp (-κf * d)) / (I + N0)

/-- Defining equation for `downlinkSINR`. -/
theorem downlinkSINR_def (Pt Gc ho d α κf I N0 : ℝ) :
    downlinkSINR Pt Gc ho d α κf I N0 =
      (Pt * Gc * ho * d ^ (-α) * Real.exp (-κf * d)) / (I + N0) := (rfl)

/-- For $P_{\mathrm{t}} > 0$, $G_{\mathrm{c}} > 0$, $d > 0$, and $I + N_0 > 0$, the downlink SINR
exceeds $\tau_{\mathrm{c}}$ iff the desired fading gain $h_{\mathrm{o}}$ exceeds
$\frac{\tau_{\mathrm{c}} (I + N_0) d^\alpha e^{\kappa_f d}}{P_{\mathrm{t}} G_{\mathrm{c}}}$. -/
theorem downlinkSINR_gt_iff {Pt Gc ho d α κf I N0 τc : ℝ}
    (hPt : 0 < Pt) (hGc : 0 < Gc) (hd : 0 < d) (hIN : 0 < I + N0) :
    τc < downlinkSINR Pt Gc ho d α κf I N0 ↔
      (τc * (I + N0) * d ^ α * Real.exp (κf * d)) / (Pt * Gc) < ho := by
  have hdα : 0 < d ^ (-α) := Real.rpow_pos_of_pos hd _
  have hdα' : 0 < d ^ α := Real.rpow_pos_of_pos hd _
  have hexp : 0 < Real.exp (-κf * d) := Real.exp_pos _
  have hPtGc : 0 < Pt * Gc := mul_pos hPt hGc
  rw [downlinkSINR_def, lt_div_iff₀ hIN, div_lt_iff₀ hPtGc]
  have hpow_cancel : d ^ α * d ^ (-α) = 1 := by
    rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
  have hexp_cancel : Real.exp (κf * d) * Real.exp (-κf * d) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_right h (mul_pos hdα' (Real.exp_pos (κf * d)))
    calc τc * (I + N0) * d ^ α * Real.exp (κf * d)
        = (τc * (I + N0)) * (d ^ α * Real.exp (κf * d)) := by ring
      _ < (Pt * Gc * ho * d ^ (-α) * Real.exp (-κf * d)) *
            (d ^ α * Real.exp (κf * d)) := hmul
      _ = ho * (Pt * Gc) * (d ^ α * d ^ (-α)) *
            (Real.exp (κf * d) * Real.exp (-κf * d)) := by ring
      _ = ho * (Pt * Gc) := by rw [hpow_cancel, hexp_cancel, mul_one, mul_one]
  · intro h
    have hmul := mul_lt_mul_of_pos_right h (mul_pos hdα hexp)
    calc τc * (I + N0)
        = (τc * (I + N0)) * (d ^ α * d ^ (-α)) *
            (Real.exp (κf * d) * Real.exp (-κf * d)) := by
          rw [hpow_cancel, hexp_cancel, mul_one, mul_one]
      _ = (τc * (I + N0) * d ^ α * Real.exp (κf * d)) *
            (d ^ (-α) * Real.exp (-κf * d)) := by ring
      _ < (ho * (Pt * Gc)) * (d ^ (-α) * Real.exp (-κf * d)) := hmul
      _ = Pt * Gc * ho * d ^ (-α) * Real.exp (-κf * d) := by ring

/-- UAV activation probability $\mathrm{p_a} = 1 - p_{\mathrm{idle}}$ that the typical UAV
detects at least one vehicle within its full-scan sensing zone. -/
def uavActivationProbFromVoid (pIdle : ℝ) : ℝ :=
  1 - pIdle

/-- Defining equation for `uavActivationProbFromVoid`. -/
theorem uavActivationProbFromVoid_def (pIdle : ℝ) :
    uavActivationProbFromVoid pIdle = 1 - pIdle := (rfl)

/-- Downlink per-vehicle data rate $\mathcal{R} = (B / L) \log_2(1 + \mathrm{SINR}_k)$ when $L$
vehicles share system bandwidth $B$ in the current sector. -/
def downlinkRate (B : ℝ) (L : ℕ) (sinr : ℝ) : ℝ :=
  (B / (L : ℝ)) * Real.logb 2 (1 + sinr)

/-- Defining equation for `downlinkRate`. -/
theorem downlinkRate_def (B : ℝ) (L : ℕ) (sinr : ℝ) :
    downlinkRate B L sinr = (B / (L : ℝ)) * Real.logb 2 (1 + sinr) := (rfl)

/-- Target SINR threshold $\tau_k = 2^{\tau k / B} - 1$ corresponding to rate threshold $\tau$
under sector load $k$ and bandwidth $B$. -/
def rateThresholdSINR (B τ : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (τ * (k : ℝ) / B) - 1

/-- Defining equation for `rateThresholdSINR`. -/
theorem rateThresholdSINR_def (B τ : ℝ) (k : ℕ) :
    rateThresholdSINR B τ k = (2 : ℝ) ^ (τ * (k : ℝ) / B) - 1 := (rfl)

/-- For $B > 0$, $L \ge 1$, and $1 + \mathrm{SINR} > 0$, the per-vehicle downlink rate
$(B / L)\log_2(1 + \mathrm{SINR})$ exceeds $\tau$ iff
$\mathrm{SINR} > 2^{\tau L / B} - 1$. -/
theorem downlinkRate_gt_iff_sinr_gt {B τ sinr : ℝ} {L : ℕ}
    (hB : 0 < B) (hL : 0 < L) (hsinr : 0 < 1 + sinr) :
    τ < downlinkRate B L sinr ↔ rateThresholdSINR B τ L < sinr := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hBL : 0 < B / (L : ℝ) := div_pos hB hLpos
  rw [downlinkRate_def, rateThresholdSINR_def, ← div_lt_iff₀' hBL, div_div_eq_mul_div,
    Real.lt_logb_iff_rpow_lt (by norm_num) hsinr, sub_lt_iff_lt_add']

/-- Typical rate coverage $\tilde{r}_{\mathrm{c}}^k(\tau) =
\mathbb{P}(R_k \le r_{\mathrm{s}}) \cdot r_{\mathrm{c}}^k(\tau)$. -/
def typicalRateCoverage (pDetect rc : ℝ) : ℝ :=
  pDetect * rc

/-- Defining equation for `typicalRateCoverage`. -/
theorem typicalRateCoverage_def (pDetect rc : ℝ) :
    typicalRateCoverage pDetect rc = pDetect * rc := (rfl)

end Papers.arxiv_2606_28940
