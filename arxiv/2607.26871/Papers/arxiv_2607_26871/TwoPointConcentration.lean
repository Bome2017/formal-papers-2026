module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Point Concentration and One-Large-Summand Variance Bound

Self-contained two-point concentration estimates for sums of independent square-integrable real
random variables in `arXiv:2607.26871` (`arXiv:2607.26871v1`), formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2607_26871.twoPointRound`: nearest-point rounding map
  $\phi : \mathbb{R} \to \{-2, 0, 2\}$.
- `Papers.arxiv_2607_26871.distTwoPoint`: distance $\mathrm{dist}(z, \{-1, 1\}) = ||z| - 1|$ to
  the two-point set $E = \{-1, 1\}$.
- `Papers.arxiv_2607_26871.distDiffSet`: distance
  $\mathrm{dist}(t, \{-2, 0, 2\}) = |t - \phi(t)|$ to the difference set $D = E - E = \{-2, 0, 2\}$.
- `Papers.arxiv_2607_26871.min_variance_le_of_two_point_concentration`: two-summand variance
  bound $\min\{\mathrm{Var}(X), \mathrm{Var}(Y)\} \le 800 \rho^2 / \mathrm{Var}(X + Y)$ under
  $\mathbb{E}[(|X + Y| - 1)^2] \le \rho^2$.
- `Papers.arxiv_2607_26871.exists_erase_variance_le_of_two_point_concentration`:
  one-large-summand bound locating a coordinate $k$ with
  $\mathrm{Var}(\sum_{i \neq k} Y_i) \le 1600 \eta / \mathrm{Var}(\sum_i Y_i)$ under
  $\mathbb{E}[(|\sum_i Y_i| - 1)^2] \le \eta \le 1$.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 3.2 ("One-coordinate approximation"),  and
     (lines 4086–4579).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open MeasureTheory ProbabilityTheory

/-! ### Nearest-point rounding to $\{-2, 0, 2\}$ and pointwise distance inequalities -/

/-- Nearest-point rounding map $\phi : \mathbb{R} \to \{-2, 0, 2\}$ sending $(1, \infty)$ to $2$,
$[-1, 1]$ to $0$, and $(-\infty, -1)$ to $-2$. -/
def twoPointRound (t : ℝ) : ℝ :=
  if 1 < t then 2 else if t < -1 then -2 else 0

/-- Explicit piecewise formula for `twoPointRound`. -/
theorem twoPointRound_def (t : ℝ) :
    twoPointRound t = if 1 < t then 2 else if t < -1 then -2 else 0 := by
  rfl

/-- On $(1, \infty)$, `twoPointRound` evaluates to $2$. -/
@[simp] theorem twoPointRound_of_gt_one {t : ℝ} (ht : 1 < t) : twoPointRound t = 2 := by
  rw [twoPointRound_def]
  split_ifs
  rfl

/-- On $(-\infty, -1)$, `twoPointRound` evaluates to $-2$. -/
@[simp] theorem twoPointRound_of_lt_neg_one {t : ℝ} (ht : t < -1) : twoPointRound t = -2 := by
  rw [twoPointRound_def]
  split_ifs with h1
  · linarith
  · rfl

/-- On $[-1, 1]$, `twoPointRound` vanishes. -/
theorem twoPointRound_of_mem_Icc {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) : twoPointRound t = 0 := by
  rw [twoPointRound_def]
  split_ifs <;> linarith

/-- Evaluation of `twoPointRound` at $0$. -/
@[simp] theorem twoPointRound_zero : twoPointRound 0 = 0 := by
  exact twoPointRound_of_mem_Icc (by norm_num) (by norm_num)

/-- Evaluation of `twoPointRound` at $1$. -/
@[simp] theorem twoPointRound_one : twoPointRound 1 = 0 := by
  exact twoPointRound_of_mem_Icc (by norm_num) (by norm_num)

/-- Evaluation of `twoPointRound` at $-1$. -/
theorem twoPointRound_neg_one : twoPointRound (-1) = 0 := by
  exact twoPointRound_of_mem_Icc (by norm_num) (by norm_num)

/-- Odd symmetry $\phi(-t) = -\phi(t)$ of `twoPointRound`. -/
@[simp] theorem twoPointRound_neg (t : ℝ) : twoPointRound (-t) = -twoPointRound t := by
  simp only [twoPointRound_def]
  split_ifs <;> linarith

/-- Uniform bound $|\phi(t)| \le 2$ on `twoPointRound`. -/
theorem abs_twoPointRound_le (t : ℝ) : |twoPointRound t| ≤ 2 := by
  rw [twoPointRound_def]
  split_ifs <;> norm_num

/-- Borel measurability of `twoPointRound`. -/
theorem measurable_twoPointRound : Measurable twoPointRound := by
  unfold twoPointRound
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

/-- Distance $\mathrm{dist}(z, \{-1, 1\}) = | |z| - 1 |$ from $z \in \mathbb{R}$ to $\{-1, 1\}$. -/
def distTwoPoint (z : ℝ) : ℝ :=
  |(|z| - 1)|

/-- Explicit formula for `distTwoPoint`. -/
theorem distTwoPoint_def (z : ℝ) : distTwoPoint z = |(|z| - 1)| := by
  rfl

/-- Nonnegativity of `distTwoPoint`. -/
theorem distTwoPoint_nonneg (z : ℝ) : 0 ≤ distTwoPoint z := by
  rw [distTwoPoint_def]
  exact abs_nonneg _

/-- Even symmetry of `distTwoPoint`. -/
@[simp] theorem distTwoPoint_neg (z : ℝ) : distTwoPoint (-z) = distTwoPoint z := by
  simp [distTwoPoint]

/-- Square identity $\mathrm{dist}(z, \{-1, 1\})^2 = (|z| - 1)^2$. -/
@[simp] theorem distTwoPoint_sq (z : ℝ) : distTwoPoint z ^ 2 = (|z| - 1) ^ 2 := by
  rw [distTwoPoint_def]
  exact sq_abs _

/-- Borel measurability of `distTwoPoint`. -/
theorem measurable_distTwoPoint : Measurable distTwoPoint := by
  unfold distTwoPoint
  exact continuous_abs.measurable.comp
    ((continuous_abs.measurable.comp measurable_id).sub measurable_const)

/-- Identification of `distTwoPoint z` with $\min\{|z - 1|, |z + 1|\}$. -/
theorem distTwoPoint_eq_min (z : ℝ) : distTwoPoint z = min |z - 1| |z + 1| := by
  rw [distTwoPoint_def]
  rcases le_total 0 z with hz | hz
  · have hle : |z - 1| ≤ |z + 1| := by
      rcases le_total z 1 with hz1 | hz1
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    rw [abs_of_nonneg hz, min_eq_left hle]
  · have hle : |z + 1| ≤ |z - 1| := by
      rcases le_total (-1) z with hz1 | hz1
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    rw [abs_of_nonpos hz, min_eq_right hle]
    have hneg : -z - 1 = -(z + 1) := by ring
    rw [hneg, abs_neg]

/-- Distance $\mathrm{dist}(t, \{-2, 0, 2\}) = |t - \phi(t)|$ from $t \in \mathbb{R}$ to
$D = \{-2, 0, 2\}$. -/
def distDiffSet (t : ℝ) : ℝ :=
  |t - twoPointRound t|

/-- Explicit formula for `distDiffSet`. -/
theorem distDiffSet_def (t : ℝ) : distDiffSet t = |t - twoPointRound t| := by
  rfl

/-- Nonnegativity of `distDiffSet`. -/
theorem distDiffSet_nonneg (t : ℝ) : 0 ≤ distDiffSet t := by
  rw [distDiffSet_def]
  exact abs_nonneg _

/-- Even symmetry of `distDiffSet`. -/
@[simp] theorem distDiffSet_neg (t : ℝ) : distDiffSet (-t) = distDiffSet t := by
  rw [distDiffSet_def, distDiffSet_def, twoPointRound_neg]
  have h : -t - -twoPointRound t = -(t - twoPointRound t) := by ring
  rw [h, abs_neg]

/-- Borel measurability of `distDiffSet`. -/
theorem measurable_distDiffSet : Measurable distDiffSet := by
  unfold distDiffSet
  exact continuous_abs.measurable.comp (measurable_id.sub measurable_twoPointRound)

/-- Identification of `distDiffSet t` with $\min\{|t + 2|, |t|, |t - 2|\}$, confirming that
`twoPointRound t` is a nearest point of $\{-2, 0, 2\}$ to $t$. -/
theorem distDiffSet_eq_min (t : ℝ) : distDiffSet t = min |t + 2| (min |t| |t - 2|) := by
  rw [distDiffSet_def, twoPointRound_def]
  split_ifs with h1 h2
  · have ha : |t - 2| ≤ |t| := by
      rcases le_total t 2 with ht2 | ht2
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have hb : |t - 2| ≤ |t + 2| := by
      rcases le_total t 2 with ht2 | ht2
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    rw [min_eq_right ha, min_eq_right hb]
  · have hsub : t - -2 = t + 2 := by ring
    rw [hsub]
    have ha : |t + 2| ≤ |t| := by
      rcases le_total t (-2) with ht2 | ht2
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hb : |t + 2| ≤ |t - 2| := by
      rcases le_total t (-2) with ht2 | ht2
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
    rw [min_eq_left (le_min ha hb)]
  · push Not at h1 h2
    rw [sub_zero]
    have ha : |t| ≤ |t - 2| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0, abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos ht0, abs_of_nonpos (by linarith)]; linarith
    have hb : |t| ≤ |t + 2| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos ht0, abs_of_nonneg (by linarith)]; linarith
    rw [min_eq_left ha, min_eq_right hb]

/-- Subadditivity $\mathrm{dist}(u - v, D) \le \mathrm{dist}(u, E) + \mathrm{dist}(v, E)$ relating
distance to $D = E - E = \{-2, 0, 2\}$ with distance to $E = \{-1, 1\}$. -/
theorem distDiffSet_sub_le (u v : ℝ) :
    distDiffSet (u - v) ≤ distTwoPoint u + distTwoPoint v := by
  rw [distDiffSet_eq_min, distTwoPoint_eq_min, distTwoPoint_eq_min]
  rcases le_total |u - 1| |u + 1| with hu | hu <;>
    rcases le_total |v - 1| |v + 1| with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]
    calc min |u - v + 2| (min |u - v| |u - v - 2|)
        ≤ min |u - v| |u - v - 2| := min_le_right _ _
      _ ≤ |u - v| := min_le_left _ _
      _ = |(u - 1) - (v - 1)| := by ring_nf
      _ ≤ |u - 1| + |v - 1| := abs_sub _ _
  · rw [min_eq_left hu, min_eq_right hv]
    calc min |u - v + 2| (min |u - v| |u - v - 2|)
        ≤ min |u - v| |u - v - 2| := min_le_right _ _
      _ ≤ |u - v - 2| := min_le_right _ _
      _ = |(u - 1) - (v + 1)| := by ring_nf
      _ ≤ |u - 1| + |v + 1| := abs_sub _ _
  · rw [min_eq_right hu, min_eq_left hv]
    calc min |u - v + 2| (min |u - v| |u - v - 2|)
        ≤ |u - v + 2| := min_le_left _ _
      _ = |(u + 1) - (v - 1)| := by ring_nf
      _ ≤ |u + 1| + |v - 1| := abs_sub _ _
  · rw [min_eq_right hu, min_eq_right hv]
    calc min |u - v + 2| (min |u - v| |u - v - 2|)
        ≤ min |u - v| |u - v - 2| := min_le_right _ _
      _ ≤ |u - v| := min_le_left _ _
      _ = |(u + 1) - (v + 1)| := by ring_nf
      _ ≤ |u + 1| + |v + 1| := abs_sub _ _

/-- Lipschitz triangle inequality $\mathrm{dist}(a, D) \le |a - b| + \mathrm{dist}(b, D)$. -/
theorem distDiffSet_triangle (a b : ℝ) : distDiffSet a ≤ |a - b| + distDiffSet b := by
  rw [distDiffSet_eq_min a, distDiffSet_eq_min b]
  have h1 : min |a + 2| (min |a| |a - 2|) ≤ |a - b| + |b + 2| := by
    calc min |a + 2| (min |a| |a - 2|)
        ≤ |a + 2| := min_le_left _ _
      _ = |(a - b) + (b + 2)| := by ring_nf
      _ ≤ |a - b| + |b + 2| := abs_add_le _ _
  have h2 : min |a + 2| (min |a| |a - 2|) ≤ |a - b| + |b| := by
    calc min |a + 2| (min |a| |a - 2|)
        ≤ min |a| |a - 2| := min_le_right _ _
      _ ≤ |a| := min_le_left _ _
      _ = |(a - b) + b| := by ring_nf
      _ ≤ |a - b| + |b| := abs_add_le _ _
  have h3 : min |a + 2| (min |a| |a - 2|) ≤ |a - b| + |b - 2| := by
    calc min |a + 2| (min |a| |a - 2|)
        ≤ min |a| |a - 2| := min_le_right _ _
      _ ≤ |a - 2| := min_le_right _ _
      _ = |(a - b) + (b - 2)| := by ring_nf
      _ ≤ |a - b| + |b - 2| := abs_add_le _ _
  rcases le_total |b| |b - 2| with hb1 | hb1
  · rw [min_eq_left hb1]
    rcases le_total |b + 2| |b| with hb2 | hb2
    · rw [min_eq_left hb2]; exact h1
    · rw [min_eq_right hb2]; exact h2
  · rw [min_eq_right hb1]
    rcases le_total |b + 2| |b - 2| with hb2 | hb2
    · rw [min_eq_left hb2]; exact h1
    · rw [min_eq_right hb2]; exact h3

/-- Pointwise bound on $\mathrm{dist}(\phi(\Delta_X) + \phi(\Delta_Y), D)$ in terms of the two
rounding errors and $\mathrm{dist}(\Delta_X + \Delta_Y, D)$. -/
theorem distDiffSet_add_twoPointRound_le (dx dy : ℝ) :
    distDiffSet (twoPointRound dx + twoPointRound dy) ≤
      |dx - twoPointRound dx| + |dy - twoPointRound dy| + distDiffSet (dx + dy) := by
  calc distDiffSet (twoPointRound dx + twoPointRound dy)
      ≤ |(twoPointRound dx + twoPointRound dy) - (dx + dy)| + distDiffSet (dx + dy) :=
        distDiffSet_triangle _ _
    _ = |-(dx - twoPointRound dx) + -(dy - twoPointRound dy)| + distDiffSet (dx + dy) := by
        ring_nf
    _ ≤ |-(dx - twoPointRound dx)| + |-(dy - twoPointRound dy)| + distDiffSet (dx + dy) := by
        gcongr; exact abs_add_le _ _
    _ = |dx - twoPointRound dx| + |dy - twoPointRound dy| + distDiffSet (dx + dy) := by
        rw [abs_neg, abs_neg]

/-- When $\Delta_X > 1$ and $\Delta_Y > 1$, $\phi(\Delta_X) + \phi(\Delta_Y) = 4$ has distance $2$
to $D = \{-2, 0, 2\}$. -/
theorem distDiffSet_add_twoPointRound_of_gt_one {dx dy : ℝ} (hx : 1 < dx) (hy : 1 < dy) :
    distDiffSet (twoPointRound dx + twoPointRound dy) = 2 := by
  rw [twoPointRound_of_gt_one hx, twoPointRound_of_gt_one hy, distDiffSet_def]
  have h4 : (2 : ℝ) + 2 = 4 := by norm_num
  rw [h4, twoPointRound_of_gt_one (by norm_num : (1 : ℝ) < 4)]
  norm_num

/-! ### Elementary $L^2$ Cauchy–Schwarz, Minkowski, and product-measure helpers -/

/-- Cauchy–Schwarz inequality $\int U V \, d\mu \le \|U\|_2 \|V\|_2$ for real $L^2$ functions. -/
private theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U V : α → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    ∫ x, U x * V x ∂μ ≤ Real.sqrt (∫ x, U x ^ 2 ∂μ) * Real.sqrt (∫ x, V x ^ 2 ∂μ) := by
  set a := Real.sqrt (∫ x, U x ^ 2 ∂μ)
  set b := Real.sqrt (∫ x, V x ^ 2 ∂μ)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∫ x, U x ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb2 : b ^ 2 = ∫ x, V x ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hU2 : Integrable (fun x ↦ U x ^ 2) μ := hU.integrable_sq
  have hV2 : Integrable (fun x ↦ V x ^ 2) μ := hV.integrable_sq
  have hUV : Integrable (fun x ↦ U x * V x) μ := hU.integrable_mul hV
  have hquad : ∀ s t : ℝ, 2 * s * t * (∫ x, U x * V x ∂μ) ≤ t ^ 2 * a ^ 2 + s ^ 2 * b ^ 2 := by
    intro s t
    have hnonneg : 0 ≤ ∫ x, (t * U x - s * V x) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * U x - s * V x) ^ 2) =
        fun x ↦ (t ^ 2 * U x ^ 2 - 2 * s * t * (U x * V x)) + s ^ 2 * V x ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x ↦ t ^ 2 * U x ^ 2 - 2 * s * t * (U x * V x)) μ :=
      (hU2.const_mul _).sub (hUV.const_mul _)
    rw [hexp, integral_add hsub_int (hV2.const_mul _),
      integral_sub (hU2.const_mul _) (hUV.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, ← ha2, ← hb2] at hnonneg
    linarith
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · rw [← ha_eq, zero_mul]
    by_contra hpos
    push Not at hpos
    set I := ∫ x, U x * V x ∂μ
    have h := hquad 1 ((b ^ 2 + 1) / (2 * I))
    rw [← ha_eq] at h
    have hI_ne : 2 * I ≠ 0 := by positivity
    have hsimp : 2 * 1 * ((b ^ 2 + 1) / (2 * I)) * I = b ^ 2 + 1 := by
      field_simp [hI_ne]
    linarith
  · rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
    · rw [← hb_eq, mul_zero]
      by_contra hpos
      push Not at hpos
      set I := ∫ x, U x * V x ∂μ
      have h := hquad ((a ^ 2 + 1) / (2 * I)) 1
      rw [← hb_eq] at h
      have hI_ne : 2 * I ≠ 0 := by positivity
      have hsimp : 2 * ((a ^ 2 + 1) / (2 * I)) * 1 * I = a ^ 2 + 1 := by
        field_simp [hI_ne]
      linarith
    · have h := hquad a b
      have hab_pos : 0 < 2 * a * b := by positivity
      nlinarith

/-- Triangle inequality $\|U + V\|_2 \le \|U\|_2 + \|V\|_2$ for real $L^2$ functions. -/
private theorem sqrt_integral_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {U V : α → ℝ} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    Real.sqrt (∫ x, (U x + V x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, U x ^ 2 ∂μ) + Real.sqrt (∫ x, V x ^ 2 ∂μ) := by
  set a := Real.sqrt (∫ x, U x ^ 2 ∂μ)
  set b := Real.sqrt (∫ x, V x ^ 2 ∂μ)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∫ x, U x ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hb2 : b ^ 2 = ∫ x, V x ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hU2 : Integrable (fun x ↦ U x ^ 2) μ := hU.integrable_sq
  have hV2 : Integrable (fun x ↦ V x ^ 2) μ := hV.integrable_sq
  have hUV : Integrable (fun x ↦ U x * V x) μ := hU.integrable_mul hV
  have hcs : ∫ x, U x * V x ∂μ ≤ a * b := integral_mul_le_sqrt_mul_sqrt hU hV
  have hexp : (fun x ↦ (U x + V x) ^ 2) =
      fun x ↦ (U x ^ 2 + 2 * (U x * V x)) + V x ^ 2 := by
    ext x; ring
  have hadd_int : Integrable (fun x ↦ U x ^ 2 + 2 * (U x * V x)) μ :=
    hU2.add (hUV.const_mul 2)
  have hbound : ∫ x, (U x + V x) ^ 2 ∂μ ≤ (a + b) ^ 2 := by
    rw [hexp, integral_add hadd_int hV2,
      integral_add hU2 (hUV.const_mul 2), integral_const_mul, ← ha2, ← hb2]
    linarith
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq (add_nonneg ha0 hb0))

/-- Pointwise domination $0 \le A \le B$ implies $\|A\|_2 \le \|B\|_2$. -/
private theorem sqrt_integral_sq_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (h0 : ∀ x, 0 ≤ A x) (hle : ∀ x, A x ≤ B x) :
    Real.sqrt (∫ x, A x ^ 2 ∂μ) ≤ Real.sqrt (∫ x, B x ^ 2 ∂μ) := by
  refine Real.sqrt_le_sqrt (integral_mono hA.integrable_sq hB.integrable_sq fun x ↦ ?_)
  exact pow_le_pow_left₀ (h0 x) (hle x) 2

/-- Change of variables for real integrals under a measure-preserving map. -/
private theorem integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.aemeasurable hg.aestronglyMeasurable]

/-- Any bounded Borel-measurable real function on a finite measure space belongs to $L^2$. -/
private theorem memLp_two_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    MemLp f 2 μ := by
  refine MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hC x

/-- `distTwoPoint ∘ f` belongs to $L^2$ whenever `f` belongs to $L^2$ on a finite measure space. -/
private theorem memLp_distTwoPoint_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ distTwoPoint (f x)) 2 μ := by
  have h : MemLp (|(|f| - fun _ ↦ (1 : ℝ))|) 2 μ := (hf.abs.sub (memLp_const 1)).abs
  convert h using 1
  ext x
  simp [distTwoPoint_def]

/-- `distDiffSet ∘ f` belongs to $L^2$ whenever `f` belongs to $L^2$ on a finite measure space,
since $|t - \phi(t)| \le |t| + 2$. -/
private theorem memLp_distDiffSet_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) (hf_meas : Measurable f) :
    MemLp (fun x ↦ distDiffSet (f x)) 2 μ := by
  have hphi : MemLp (fun x ↦ twoPointRound (f x)) 2 μ :=
    memLp_two_of_bdd (measurable_twoPointRound.comp hf_meas) fun x ↦ abs_twoPointRound_le (f x)
  have h : MemLp (|f - fun x ↦ twoPointRound (f x)|) 2 μ := (hf.sub hphi).abs
  convert h using 1
  ext x
  simp [distDiffSet_def]

/-- Symmetrization of tail probabilities for independent copies:
$(\mu \times \mu)(\{p \mid p_1 - p_2 < -1\}) = (\mu \times \mu)(\{p \mid p_1 - p_2 > 1\})$. -/
private theorem measureReal_sub_lt_neg_one_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ.prod μ).real {p : ℝ × ℝ | p.1 - p.2 < -1} =
      (μ.prod μ).real {p : ℝ × ℝ | 1 < p.1 - p.2} := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | 1 < p.1 - p.2} :=
    measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)
  have hpre : Prod.swap ⁻¹' {p : ℝ × ℝ | 1 < p.1 - p.2} = {p : ℝ × ℝ | p.1 - p.2 < -1} := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_ofPred]
    constructor <;> intro h <;> linarith
  rw [← hpre, measureReal_def, measureReal_def,
    Measure.measurePreserving_swap.measure_preimage hmeas.nullMeasurableSet]

/-- Second moment of $\phi(X - X')$ under $\mu \times \mu$:
$\int \phi(p_1 - p_2)^2 \, d(\mu \times \mu) = 8 (\mu \times \mu)(\{p_1 - p_2 > 1\})$. -/
private theorem integral_twoPointRound_sub_sq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫ p : ℝ × ℝ, twoPointRound (p.1 - p.2) ^ 2 ∂(μ.prod μ) =
      8 * (μ.prod μ).real {p : ℝ × ℝ | 1 < p.1 - p.2} := by
  set Spos : Set (ℝ × ℝ) := {p | 1 < p.1 - p.2}
  set Sneg : Set (ℝ × ℝ) := {p | p.1 - p.2 < -1}
  have hpos_meas : MeasurableSet Spos :=
    measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)
  have hneg_meas : MeasurableSet Sneg :=
    measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const
  have hpt : (fun p : ℝ × ℝ ↦ twoPointRound (p.1 - p.2) ^ 2) =
      fun p ↦ Spos.indicator (fun _ ↦ (4 : ℝ)) p + Sneg.indicator (fun _ ↦ (4 : ℝ)) p := by
    ext p
    simp only [twoPointRound_def, Spos, Sneg, Set.indicator_apply, Set.mem_ofPred]
    split_ifs with h1 h2
    · linarith
    · norm_num
    · norm_num
    · norm_num
  have hint_pos : Integrable (Spos.indicator fun _ : ℝ × ℝ ↦ (4 : ℝ)) (μ.prod μ) :=
    (integrable_const (4 : ℝ)).indicator hpos_meas
  have hint_neg : Integrable (Sneg.indicator fun _ : ℝ × ℝ ↦ (4 : ℝ)) (μ.prod μ) :=
    (integrable_const (4 : ℝ)).indicator hneg_meas
  rw [hpt, integral_add hint_pos hint_neg,
    integral_indicator_const (4 : ℝ) hpos_meas, integral_indicator_const (4 : ℝ) hneg_meas,
    smul_eq_mul, smul_eq_mul, measureReal_sub_lt_neg_one_eq μ]
  ring

/-- Symmetrized variance identity
$\int (p_1 - p_2)^2 \, d(\mu \times \mu) = 2 \mathrm{Var}(\mathrm{id}; \mu)$. -/
private theorem integral_sub_sq_prod_self (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(μ.prod μ) = 2 * Var[id; μ] := by
  have hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (μ.prod μ) :=
    hμ2.comp_measurePreserving measurePreserving_fst
  have hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (μ.prod μ) :=
    hμ2.comp_measurePreserving measurePreserving_snd
  have hmul : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := hfst.integrable_mul hsnd
  have hsub_int : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 - 2 * (p.1 * p.2)) (μ.prod μ) :=
    hfst.integrable_sq.sub (hmul.const_mul 2)
  have hexp : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) =
      fun p ↦ (p.1 ^ 2 - 2 * (p.1 * p.2)) + p.2 ^ 2 := by
    ext p; ring
  have h1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = ∫ x, x ^ 2 ∂μ :=
    integral_comp_measurePreserving measurePreserving_fst (measurable_id.pow_const 2)
  have h2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = ∫ x, x ^ 2 ∂μ :=
    integral_comp_measurePreserving measurePreserving_snd (measurable_id.pow_const 2)
  have h12 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ.prod μ) = (∫ x, x ∂μ) ^ 2 := by
    rw [integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), sq]
  rw [hexp, integral_add hsub_int hsnd.integrable_sq,
    integral_sub hfst.integrable_sq (hmul.const_mul 2),
    integral_const_mul, h1, h2, h12, variance_eq_sub hμ2]
  simp only [Pi.pow_apply, id_eq]
  ring

/-! ### Two-summand concentration bound -/

/-- Upper bound $\sqrt{\mathrm{Var}(S)} \le 1 + \rho$ from $\mathbb{E}[(|S| - 1)^2] \le \rho^2$. -/
private theorem sqrt_variance_le_one_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : MemLp S 2 P) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hconc : ∫ ω, (|S ω| - 1) ^ 2 ∂P ≤ ρ ^ 2) :
    Real.sqrt (Var[S; P]) ≤ 1 + ρ := by
  have hvar_le : Var[S; P] ≤ ∫ ω, S ω ^ 2 ∂P :=
    variance_le_expectation_sq hS.aestronglyMeasurable
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have hd : MemLp (fun ω ↦ distTwoPoint (S ω)) 2 P := memLp_distTwoPoint_comp hS
  have hdom : ∫ ω, S ω ^ 2 ∂P ≤ ∫ ω, (1 + distTwoPoint (S ω)) ^ 2 ∂P := by
    refine integral_mono hS.integrable_sq (h1.add hd).integrable_sq fun ω ↦ ?_
    have habs : |S ω| ≤ 1 + distTwoPoint (S ω) := by
      rw [distTwoPoint_def]
      calc |S ω| = 1 + (|S ω| - 1) := by ring
        _ ≤ 1 + |(|S ω| - 1)| := by gcongr; exact le_abs_self _
    calc S ω ^ 2 = |S ω| ^ 2 := (sq_abs _).symm
      _ ≤ (1 + distTwoPoint (S ω)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc Real.sqrt (Var[S; P])
      ≤ Real.sqrt (∫ ω, S ω ^ 2 ∂P) := Real.sqrt_le_sqrt hvar_le
    _ ≤ Real.sqrt (∫ ω, (1 + distTwoPoint (S ω)) ^ 2 ∂P) := Real.sqrt_le_sqrt hdom
    _ ≤ Real.sqrt (∫ _ : Ω, (1 : ℝ) ^ 2 ∂P) +
          Real.sqrt (∫ ω, distTwoPoint (S ω) ^ 2 ∂P) := sqrt_integral_add_sq_le h1 hd
    _ = 1 + Real.sqrt (∫ ω, (|S ω| - 1) ^ 2 ∂P) := by
        simp [distTwoPoint_sq]
    _ ≤ 1 + ρ := by
        gcongr
        exact (Real.sqrt_le_sqrt hconc).trans_eq (Real.sqrt_sq hρ0)

/-- Core asymmetric half of the two-summand estimate on laws $(\mu_X, \mu_Y)$ assuming
$\mathrm{Var}(X) \ge \sigma^2 / 2$. -/
private theorem variance_right_le_on_laws (μX μY : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hX2 : MemLp id 2 μX) (hY2 : MemLp id 2 μY)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hconc : ∫ p : ℝ × ℝ, (|p.1 + p.2| - 1) ^ 2 ∂(μX.prod μY) ≤ ρ ^ 2)
    (hσ_le : Real.sqrt (Var[id; μX] + Var[id; μY]) ≤ 1 + ρ)
    (hV_pos : 0 < Var[id; μX] + Var[id; μY])
    (hX_large : (Var[id; μX] + Var[id; μY]) / 2 ≤ Var[id; μX]) :
    Var[id; μY] ≤ 800 * ρ ^ 2 / (Var[id; μX] + Var[id; μY]) := by
  set V := Var[id; μX] + Var[id; μY]
  set σ := Real.sqrt V
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hV_pos
  have hσ2 : σ ^ 2 = V := Real.sq_sqrt hV_pos.le
  have hY_half : Var[id; μY] ≤ V / 2 := by linarith
  by_cases hsmall : σ < 6 * Real.sqrt ρ
  · have h1 : V < 36 * ρ := by
      have hsq : σ ^ 2 < (6 * Real.sqrt ρ) ^ 2 :=
        pow_lt_pow_left₀ hsmall hσ_pos.le (by norm_num)
      rw [hσ2, mul_pow, Real.sq_sqrt hρ0] at hsq
      linarith
    have h2 : V ^ 2 < 1296 * ρ ^ 2 := by
      have hsq : V ^ 2 < (36 * ρ) ^ 2 := pow_lt_pow_left₀ h1 hV_pos.le (by norm_num)
      linarith
    calc Var[id; μY]
        ≤ V / 2 := hY_half
      _ = V ^ 2 / (2 * V) := by field_simp [hV_pos.ne']
      _ ≤ 1296 * ρ ^ 2 / (2 * V) := by gcongr
      _ = 648 * ρ ^ 2 / V := by ring
      _ ≤ 800 * ρ ^ 2 / V := by gcongr; norm_num
  · push Not at hsmall
    have hsqrt_ge : ρ ≤ Real.sqrt ρ := by
      have hρ_sq : ρ ^ 2 ≤ ρ := by nlinarith
      exact (Real.sqrt_sq hρ0).symm.trans_le (Real.sqrt_le_sqrt hρ_sq)
    have hσ_ge_6ρ : 6 * ρ ≤ σ := by linarith
    -- Construct the 4-fold independent-copy law Q = (μX × μX) × (μY × μY)
    let Q : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (μX.prod μX).prod (μY.prod μY)
    have hmp11 : MeasurePreserving (Prod.map Prod.fst Prod.fst) Q (μX.prod μY) :=
      measurePreserving_fst.prod measurePreserving_fst
    have hmp21 : MeasurePreserving (Prod.map Prod.snd Prod.fst) Q (μX.prod μY) :=
      measurePreserving_snd.prod measurePreserving_fst
    have hmp12 : MeasurePreserving (Prod.map Prod.fst Prod.snd) Q (μX.prod μY) :=
      measurePreserving_fst.prod measurePreserving_snd
    have hmp22 : MeasurePreserving (Prod.map Prod.snd Prod.snd) Q (μX.prod μY) :=
      measurePreserving_snd.prod measurePreserving_snd
    -- Base L^2 concentration on μX × μY
    let gE : ℝ × ℝ → ℝ := fun p ↦ distTwoPoint (p.1 + p.2)
    have hgE_meas : Measurable gE :=
      measurable_distTwoPoint.comp (measurable_fst.add measurable_snd)
    have hgE_lp : MemLp gE 2 (μX.prod μY) := by
      have hp1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (μX.prod μY) :=
        hX2.comp_measurePreserving measurePreserving_fst
      have hp2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (μX.prod μY) :=
        hY2.comp_measurePreserving measurePreserving_snd
      exact memLp_distTwoPoint_comp (hp1.add hp2)
    have hgE_norm : Real.sqrt (∫ p, gE p ^ 2 ∂(μX.prod μY)) ≤ ρ := by
      have heq : (fun p : ℝ × ℝ ↦ gE p ^ 2) = fun p ↦ (|p.1 + p.2| - 1) ^ 2 := by
        ext p; exact distTwoPoint_sq _
      rw [heq]
      exact (Real.sqrt_le_sqrt hconc).trans_eq (Real.sqrt_sq hρ0)
    -- Four identically distributed L^2 concentration terms on Q
    let U11 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := gE ∘ Prod.map Prod.fst Prod.fst
    let U21 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := gE ∘ Prod.map Prod.snd Prod.fst
    let U12 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := gE ∘ Prod.map Prod.fst Prod.snd
    let U22 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := gE ∘ Prod.map Prod.snd Prod.snd
    have hU11_lp : MemLp U11 2 Q := hgE_lp.comp_measurePreserving hmp11
    have hU21_lp : MemLp U21 2 Q := hgE_lp.comp_measurePreserving hmp21
    have hU12_lp : MemLp U12 2 Q := hgE_lp.comp_measurePreserving hmp12
    have hU22_lp : MemLp U22 2 Q := hgE_lp.comp_measurePreserving hmp22
    have hU11_le : Real.sqrt (∫ q, U11 q ^ 2 ∂Q) ≤ ρ := by
      change Real.sqrt (∫ q, (fun p ↦ gE p ^ 2) (Prod.map Prod.fst Prod.fst q) ∂Q) ≤ ρ
      rwa [integral_comp_measurePreserving hmp11 (hgE_meas.pow_const 2)]
    have hU21_le : Real.sqrt (∫ q, U21 q ^ 2 ∂Q) ≤ ρ := by
      change Real.sqrt (∫ q, (fun p ↦ gE p ^ 2) (Prod.map Prod.snd Prod.fst q) ∂Q) ≤ ρ
      rwa [integral_comp_measurePreserving hmp21 (hgE_meas.pow_const 2)]
    have hU12_le : Real.sqrt (∫ q, U12 q ^ 2 ∂Q) ≤ ρ := by
      change Real.sqrt (∫ q, (fun p ↦ gE p ^ 2) (Prod.map Prod.fst Prod.snd q) ∂Q) ≤ ρ
      rwa [integral_comp_measurePreserving hmp12 (hgE_meas.pow_const 2)]
    have hU22_le : Real.sqrt (∫ q, U22 q ^ 2 ∂Q) ≤ ρ := by
      change Real.sqrt (∫ q, (fun p ↦ gE p ^ 2) (Prod.map Prod.snd Prod.snd q) ∂Q) ≤ ρ
      rwa [integral_comp_measurePreserving hmp22 (hgE_meas.pow_const 2)]
    -- Differences Δ_X = q.1.1 - q.1.2 and Δ_Y = q.2.1 - q.2.2
    let dX : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ q.1.1 - q.1.2
    let dY : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ q.2.1 - q.2.2
    have hdX_meas : Measurable dX :=
      (measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)
    have hdY_meas : Measurable dY :=
      (measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)
    have hdX_lp_pair : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2 (μX.prod μX) :=
      (hX2.comp_measurePreserving measurePreserving_fst).sub
        (hX2.comp_measurePreserving measurePreserving_snd)
    have hdY_lp_pair : MemLp (fun p : ℝ × ℝ ↦ p.1 - p.2) 2 (μY.prod μY) :=
      (hY2.comp_measurePreserving measurePreserving_fst).sub
        (hY2.comp_measurePreserving measurePreserving_snd)
    have hdX_lp : MemLp dX 2 Q := hdX_lp_pair.comp_measurePreserving measurePreserving_fst
    have hdY_lp : MemLp dY 2 Q := hdY_lp_pair.comp_measurePreserving measurePreserving_snd
    -- Rounding error bounds on Δ_X, Δ_Y, and Δ_X + Δ_Y (each ≤ 2ρ in L^2)
    have herrX_pair :
        Real.sqrt (∫ p : ℝ × ℝ, distDiffSet (p.1 - p.2) ^ 2 ∂(μX.prod μX)) ≤ 2 * ρ := by
      have hQ_eq : ∫ q, distDiffSet (dX q) ^ 2 ∂Q =
          ∫ p : ℝ × ℝ, distDiffSet (p.1 - p.2) ^ 2 ∂(μX.prod μX) :=
        integral_comp_measurePreserving measurePreserving_fst
          ((measurable_distDiffSet.comp (measurable_fst.sub measurable_snd)).pow_const 2)
      rw [← hQ_eq]
      calc Real.sqrt (∫ q, distDiffSet (dX q) ^ 2 ∂Q)
          ≤ Real.sqrt (∫ q, (U11 q + U21 q) ^ 2 ∂Q) := by
            refine sqrt_integral_sq_mono (memLp_distDiffSet_comp hdX_lp hdX_meas)
              (hU11_lp.add hU21_lp) (fun _ ↦ distDiffSet_nonneg _) fun q ↦ ?_
            have hsub : dX q = (q.1.1 + q.2.1) - (q.1.2 + q.2.1) := by dsimp [dX]; ring
            rw [hsub]
            exact distDiffSet_sub_le _ _
        _ ≤ Real.sqrt (∫ q, U11 q ^ 2 ∂Q) + Real.sqrt (∫ q, U21 q ^ 2 ∂Q) :=
            sqrt_integral_add_sq_le hU11_lp hU21_lp
        _ ≤ ρ + ρ := add_le_add hU11_le hU21_le
        _ = 2 * ρ := by ring
    have herrY_pair :
        Real.sqrt (∫ p : ℝ × ℝ, distDiffSet (p.1 - p.2) ^ 2 ∂(μY.prod μY)) ≤ 2 * ρ := by
      have hQ_eq : ∫ q, distDiffSet (dY q) ^ 2 ∂Q =
          ∫ p : ℝ × ℝ, distDiffSet (p.1 - p.2) ^ 2 ∂(μY.prod μY) :=
        integral_comp_measurePreserving measurePreserving_snd
          ((measurable_distDiffSet.comp (measurable_fst.sub measurable_snd)).pow_const 2)
      rw [← hQ_eq]
      calc Real.sqrt (∫ q, distDiffSet (dY q) ^ 2 ∂Q)
          ≤ Real.sqrt (∫ q, (U11 q + U12 q) ^ 2 ∂Q) := by
            refine sqrt_integral_sq_mono (memLp_distDiffSet_comp hdY_lp hdY_meas)
              (hU11_lp.add hU12_lp) (fun _ ↦ distDiffSet_nonneg _) fun q ↦ ?_
            have hsub : dY q = (q.1.1 + q.2.1) - (q.1.1 + q.2.2) := by dsimp [dY]; ring
            rw [hsub]
            exact distDiffSet_sub_le _ _
        _ ≤ Real.sqrt (∫ q, U11 q ^ 2 ∂Q) + Real.sqrt (∫ q, U12 q ^ 2 ∂Q) :=
            sqrt_integral_add_sq_le hU11_lp hU12_lp
        _ ≤ ρ + ρ := add_le_add hU11_le hU12_le
        _ = 2 * ρ := by ring
    have herrXY : Real.sqrt (∫ q, distDiffSet (dX q + dY q) ^ 2 ∂Q) ≤ 2 * ρ := by
      calc Real.sqrt (∫ q, distDiffSet (dX q + dY q) ^ 2 ∂Q)
          ≤ Real.sqrt (∫ q, (U11 q + U22 q) ^ 2 ∂Q) := by
            refine sqrt_integral_sq_mono
              (memLp_distDiffSet_comp (hdX_lp.add hdY_lp) (hdX_meas.add hdY_meas))
              (hU11_lp.add hU22_lp) (fun _ ↦ distDiffSet_nonneg _) fun q ↦ ?_
            have hsub : dX q + dY q = (q.1.1 + q.2.1) - (q.1.2 + q.2.2) := by dsimp [dX, dY]; ring
            rw [hsub]
            exact distDiffSet_sub_le _ _
        _ ≤ Real.sqrt (∫ q, U11 q ^ 2 ∂Q) + Real.sqrt (∫ q, U22 q ^ 2 ∂Q) :=
            sqrt_integral_add_sq_le hU11_lp hU22_lp
        _ ≤ ρ + ρ := add_le_add hU11_le hU22_le
        _ = 2 * ρ := by ring
    -- Bound ‖R‖_2 ≤ 6ρ where R(q) = distDiffSet(φ(Δ_X) + φ(Δ_Y))
    let R : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
      fun q ↦ distDiffSet (twoPointRound (dX q) + twoPointRound (dY q))
    have hR_meas : Measurable R :=
      measurable_distDiffSet.comp
        ((measurable_twoPointRound.comp hdX_meas).add (measurable_twoPointRound.comp hdY_meas))
    have hR_lp : MemLp R 2 Q := by
      refine memLp_two_of_bdd hR_meas (C := 6) fun q ↦ ?_
      rw [abs_of_nonneg (distDiffSet_nonneg _)]
      calc R q = |twoPointRound (dX q) + twoPointRound (dY q) -
              twoPointRound (twoPointRound (dX q) + twoPointRound (dY q))| := rfl
        _ ≤ |twoPointRound (dX q)| + |twoPointRound (dY q)| +
              |twoPointRound (twoPointRound (dX q) + twoPointRound (dY q))| := by
            have htri1 := abs_sub (twoPointRound (dX q) + twoPointRound (dY q))
              (twoPointRound (twoPointRound (dX q) + twoPointRound (dY q)))
            have htri2 := abs_add_le (twoPointRound (dX q)) (twoPointRound (dY q))
            linarith
        _ ≤ 2 + 2 + 2 := by
            linarith [abs_twoPointRound_le (dX q), abs_twoPointRound_le (dY q),
              abs_twoPointRound_le (twoPointRound (dX q) + twoPointRound (dY q))]
        _ = 6 := by norm_num
    have hR_le_6ρ : Real.sqrt (∫ q, R q ^ 2 ∂Q) ≤ 6 * ρ := by
      let eX : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ distDiffSet (dX q)
      let eY : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ distDiffSet (dY q)
      let eXY : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ distDiffSet (dX q + dY q)
      have heX_lp : MemLp eX 2 Q := memLp_distDiffSet_comp hdX_lp hdX_meas
      have heY_lp : MemLp eY 2 Q := memLp_distDiffSet_comp hdY_lp hdY_meas
      have heXY_lp : MemLp eXY 2 Q :=
        memLp_distDiffSet_comp (hdX_lp.add hdY_lp) (hdX_meas.add hdY_meas)
      have heX_eq : ∫ q, eX q ^ 2 ∂Q =
          ∫ p : ℝ × ℝ, distDiffSet (p.1 - p.2) ^ 2 ∂(μX.prod μX) :=
        integral_comp_measurePreserving measurePreserving_fst
          ((measurable_distDiffSet.comp (measurable_fst.sub measurable_snd)).pow_const 2)
      have heY_eq : ∫ q, eY q ^ 2 ∂Q =
          ∫ p : ℝ × ℝ, distDiffSet (p.1 - p.2) ^ 2 ∂(μY.prod μY) :=
        integral_comp_measurePreserving measurePreserving_snd
          ((measurable_distDiffSet.comp (measurable_fst.sub measurable_snd)).pow_const 2)
      calc Real.sqrt (∫ q, R q ^ 2 ∂Q)
          ≤ Real.sqrt (∫ q, (eX q + eY q + eXY q) ^ 2 ∂Q) := by
            refine sqrt_integral_sq_mono hR_lp ((heX_lp.add heY_lp).add heXY_lp)
              (fun _ ↦ distDiffSet_nonneg _) fun q ↦ ?_
            exact distDiffSet_add_twoPointRound_le (dX q) (dY q)
        _ ≤ Real.sqrt (∫ q, (eX q + eY q) ^ 2 ∂Q) + Real.sqrt (∫ q, eXY q ^ 2 ∂Q) :=
            sqrt_integral_add_sq_le (heX_lp.add heY_lp) heXY_lp
        _ ≤ (Real.sqrt (∫ q, eX q ^ 2 ∂Q) + Real.sqrt (∫ q, eY q ^ 2 ∂Q)) +
              Real.sqrt (∫ q, eXY q ^ 2 ∂Q) := by
            gcongr; exact sqrt_integral_add_sq_le heX_lp heY_lp
        _ ≤ (2 * ρ + 2 * ρ) + 2 * ρ := by
            rw [heX_eq, heY_eq]
            linarith [herrX_pair, herrY_pair, herrXY]
        _ = 6 * ρ := by ring
    -- Tail product bound α * β ≤ 9 * ρ^2
    set α := (μX.prod μX).real {p : ℝ × ℝ | 1 < p.1 - p.2}
    set β := (μY.prod μY).real {p : ℝ × ℝ | 1 < p.1 - p.2}
    have hα_nonneg : 0 ≤ α := measureReal_nonneg
    have hβ_nonneg : 0 ≤ β := measureReal_nonneg
    have hαβ_le : α * β ≤ 9 * ρ ^ 2 := by
      set EX : Set (ℝ × ℝ) := {p | 1 < p.1 - p.2}
      set EY : Set (ℝ × ℝ) := {p | 1 < p.1 - p.2}
      have hEX_meas : MeasurableSet EX :=
        measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)
      have hEY_meas : MeasurableSet EY :=
        measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)
      have hprod_meas : MeasurableSet (EX ×ˢ EY) := hEX_meas.prod hEY_meas
      have hind_le : ∫ q, (EX ×ˢ EY).indicator (fun _ ↦ (4 : ℝ)) q ∂Q ≤ ∫ q, R q ^ 2 ∂Q := by
        refine integral_mono ((integrable_const (4 : ℝ)).indicator hprod_meas)
          hR_lp.integrable_sq fun q ↦ ?_
        by_cases hq : q ∈ EX ×ˢ EY
        · rw [Set.indicator_of_mem hq]
          have hR2 : R q = 2 := distDiffSet_add_twoPointRound_of_gt_one hq.1 hq.2
          rw [hR2]
          norm_num
        · rw [Set.indicator_of_notMem hq]
          exact sq_nonneg _
      have hind_eq : ∫ q, (EX ×ˢ EY).indicator (fun _ ↦ (4 : ℝ)) q ∂Q = 4 * (α * β) := by
        rw [integral_indicator_const (4 : ℝ) hprod_meas, smul_eq_mul,
          measureReal_prod_prod]
        ring
      have hR_sq_le : ∫ q, R q ^ 2 ∂Q ≤ 36 * ρ ^ 2 := by
        have hsq : (Real.sqrt (∫ q, R q ^ 2 ∂Q)) ^ 2 ≤ (6 * ρ) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hR_le_6ρ 2
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
        linarith
      linarith
    -- Lower bound α ≥ σ^2 / 18 from Var(X) ≥ σ^2 / 2 and σ ≥ 6ρ
    have hα_ge : V / 18 ≤ α := by
      let phiX : ℝ × ℝ → ℝ := fun p ↦ twoPointRound (p.1 - p.2)
      let errX : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2 - twoPointRound (p.1 - p.2)
      have hphiX_lp : MemLp phiX 2 (μX.prod μX) :=
        memLp_two_of_bdd
          (measurable_twoPointRound.comp (measurable_fst.sub measurable_snd))
          fun p ↦ abs_twoPointRound_le (p.1 - p.2)
      have herrX_lp : MemLp errX 2 (μX.prod μX) := hdX_lp_pair.sub hphiX_lp
      have hsq_eq : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) = fun p ↦ (errX p + phiX p) ^ 2 := by
        ext p; dsimp [errX, phiX]; ring
      have htri : Real.sqrt (∫ p, (p.1 - p.2) ^ 2 ∂(μX.prod μX)) ≤
          Real.sqrt (∫ p, errX p ^ 2 ∂(μX.prod μX)) +
            Real.sqrt (∫ p, phiX p ^ 2 ∂(μX.prod μX)) := by
        rw [hsq_eq]
        exact sqrt_integral_add_sq_le herrX_lp hphiX_lp
      have herrX_sq_eq : (fun p : ℝ × ℝ ↦ errX p ^ 2) =
          fun p ↦ distDiffSet (p.1 - p.2) ^ 2 := by
        ext p; exact (sq_abs _).symm
      have h2varX : σ ≤ Real.sqrt (∫ p, (p.1 - p.2) ^ 2 ∂(μX.prod μX)) := by
        rw [integral_sub_sq_prod_self μX hX2]
        exact Real.sqrt_le_sqrt (by linarith)
      have hphi_norm : 2 * σ / 3 ≤ Real.sqrt (8 * α) := by
        rw [← integral_twoPointRound_sub_sq μX]
        rw [herrX_sq_eq] at htri
        linarith
      have hsq : (2 * σ / 3) ^ 2 ≤ (Real.sqrt (8 * α)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hphi_norm 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hcalc : 4 * σ ^ 2 / 9 ≤ 8 * α := by linarith
      rw [hσ2] at hcalc
      linarith
    have hα_pos : 0 < α := by linarith
    -- Upper bound β ≤ 162 * ρ^2 / V
    have hβ_le : β ≤ 162 * ρ ^ 2 / V := by
      have h1 : β ≤ 9 * ρ ^ 2 / α := (le_div_iff₀ hα_pos).mpr (by linarith)
      have h2 : 9 * ρ ^ 2 / α ≤ 9 * ρ ^ 2 / (V / 18) := by gcongr
      calc β ≤ 9 * ρ ^ 2 / (V / 18) := h1.trans h2
        _ = 162 * ρ ^ 2 / V := by ring
    -- Deduce ‖φ(Y - Y')‖_2 = √(8β) ≤ 36ρ / σ
    have hphiY_le : Real.sqrt (8 * β) ≤ 36 * ρ / σ := by
      have h8β : 8 * β ≤ (36 * ρ / σ) ^ 2 := by
        calc 8 * β ≤ 8 * (162 * ρ ^ 2 / V) := by gcongr
          _ = 1296 * ρ ^ 2 / σ ^ 2 := by rw [hσ2]; ring
          _ = (36 * ρ / σ) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt h8β).trans_eq (Real.sqrt_sq (by positivity))
    -- Bound √(2 Var(Y)) ≤ 2ρ + 36ρ / σ ≤ 40ρ / σ and square
    have hsqrt2Y : Real.sqrt (2 * Var[id; μY]) ≤ 2 * ρ + 36 * ρ / σ := by
      let phiY : ℝ × ℝ → ℝ := fun p ↦ twoPointRound (p.1 - p.2)
      let errY : ℝ × ℝ → ℝ := fun p ↦ p.1 - p.2 - twoPointRound (p.1 - p.2)
      have hphiY_lp : MemLp phiY 2 (μY.prod μY) :=
        memLp_two_of_bdd
          (measurable_twoPointRound.comp (measurable_fst.sub measurable_snd))
          fun p ↦ abs_twoPointRound_le (p.1 - p.2)
      have herrY_lp : MemLp errY 2 (μY.prod μY) := hdY_lp_pair.sub hphiY_lp
      have hsq_eq : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) = fun p ↦ (errY p + phiY p) ^ 2 := by
        ext p; dsimp [errY, phiY]; ring
      have htri : Real.sqrt (∫ p, (p.1 - p.2) ^ 2 ∂(μY.prod μY)) ≤
          Real.sqrt (∫ p, errY p ^ 2 ∂(μY.prod μY)) +
            Real.sqrt (∫ p, phiY p ^ 2 ∂(μY.prod μY)) := by
        rw [hsq_eq]
        exact sqrt_integral_add_sq_le herrY_lp hphiY_lp
      have herrY_sq_eq : (fun p : ℝ × ℝ ↦ errY p ^ 2) =
          fun p ↦ distDiffSet (p.1 - p.2) ^ 2 := by
        ext p; exact (sq_abs _).symm
      rw [integral_sub_sq_prod_self μY hY2, herrY_sq_eq,
        integral_twoPointRound_sub_sq μY] at htri
      linarith
    have hσ_le_2 : σ ≤ 2 := by linarith
    have h2ρ_le : 2 * ρ ≤ 4 * ρ / σ := by
      rw [le_div_iff₀ hσ_pos]
      nlinarith
    have hsqrt2Y_40 : Real.sqrt (2 * Var[id; μY]) ≤ 40 * ρ / σ := by
      calc Real.sqrt (2 * Var[id; μY])
          ≤ 2 * ρ + 36 * ρ / σ := hsqrt2Y
        _ ≤ 4 * ρ / σ + 36 * ρ / σ := by gcongr
        _ = 40 * ρ / σ := by ring
    have hsq2Y : 2 * Var[id; μY] ≤ 1600 * ρ ^ 2 / V := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt2Y_40 2
      rw [Real.sq_sqrt (mul_nonneg zero_le_two (variance_nonneg _ _)), div_pow, hσ2] at hsq
      calc 2 * Var[id; μY] ≤ (40 * ρ) ^ 2 / V := hsq
        _ = 1600 * ρ ^ 2 / V := by ring
    calc Var[id; μY] = (2 * Var[id; μY]) / 2 := by ring
      _ ≤ (1600 * ρ ^ 2 / V) / 2 := by gcongr
      _ = 800 * ρ ^ 2 / V := by ring

/-- Asymmetric half of the two-summand concentration bound on an arbitrary probability space when
$\mathrm{Var}(X) \ge \mathrm{Var}(X + Y) / 2$. -/
private theorem variance_right_le_of_two_point_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hindep : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hconc : ∫ ω, (|X ω + Y ω| - 1) ^ 2 ∂P ≤ ρ ^ 2)
    (hvar_pos : 0 < Var[X + Y; P])
    (hX_large : Var[X + Y; P] / 2 ≤ Var[X; P]) :
    Var[Y; P] ≤ 800 * ρ ^ 2 / Var[X + Y; P] := by
  let μX : Measure ℝ := P.map X
  let μY : Measure ℝ := P.map Y
  have hμX_prob : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hμY_prob : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hX2 : MemLp id 2 μX :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hY2 : MemLp id 2 μY :=
    (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mpr hY
  have hvarX : Var[id; μX] = Var[X; P] := variance_id_map hX.aemeasurable
  have hvarY : Var[id; μY] = Var[Y; P] := variance_id_map hY.aemeasurable
  have hvar_add : Var[X + Y; P] = Var[id; μX] + Var[id; μY] := by
    rw [hindep.variance_add hX hY, hvarX, hvarY]
  have hprod_eq : P.map (fun ω ↦ (X ω, Y ω)) = μX.prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hindep
  have hconc_laws : ∫ p : ℝ × ℝ, (|p.1 + p.2| - 1) ^ 2 ∂(μX.prod μY) ≤ ρ ^ 2 := by
    have hf_meas : Measurable fun p : ℝ × ℝ ↦ (|p.1 + p.2| - 1) ^ 2 :=
      ((continuous_abs.measurable.comp (measurable_fst.add measurable_snd)).sub
        measurable_const).pow_const 2
    rw [← hprod_eq,
      integral_map (hX.aemeasurable.prodMk hY.aemeasurable) hf_meas.aestronglyMeasurable]
    exact hconc
  have hσ_le : Real.sqrt (Var[id; μX] + Var[id; μY]) ≤ 1 + ρ := by
    rw [← hvar_add]
    exact sqrt_variance_le_one_add (hX.add hY) hρ0 hconc
  rw [← hvarY, hvar_add]
  exact @variance_right_le_on_laws μX μY hμX_prob hμY_prob hX2 hY2 ρ hρ0 hρ1 hconc_laws hσ_le
    (hvar_add ▸ hvar_pos) (by linarith)

/-- Two-summand two-point concentration variance estimate: for independent square-integrable real
random variables $X, Y$ satisfying $\mathbb{E}[(|X + Y| - 1)^2] \le \rho^2$ with
$0 \le \rho \le 1$ and $\mathrm{Var}(X + Y) > 0$,
$\min\{\mathrm{Var}(X), \mathrm{Var}(Y)\} \le 800 \rho^2 / \mathrm{Var}(X + Y)$. -/
theorem min_variance_le_of_two_point_concentration {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hindep : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hconc : ∫ ω, (|X ω + Y ω| - 1) ^ 2 ∂P ≤ ρ ^ 2)
    (hvar_pos : 0 < Var[X + Y; P]) :
    min (Var[X; P]) (Var[Y; P]) ≤ 800 * ρ ^ 2 / Var[X + Y; P] := by
  have hvar_add : Var[X + Y; P] = Var[X; P] + Var[Y; P] := hindep.variance_add hX hY
  rcases le_total (Var[X + Y; P] / 2) (Var[X; P]) with hX_large | hX_small
  · exact (min_le_right _ _).trans
      (variance_right_le_of_two_point_concentration hindep hX hY hρ0 hρ1 hconc hvar_pos hX_large)
  · have hYX_eq : Y + X = X + Y := add_comm Y X
    have hY_large : Var[Y + X; P] / 2 ≤ Var[Y; P] := by
      rw [hYX_eq]; linarith
    have hconc_YX : ∫ ω, (|Y ω + X ω| - 1) ^ 2 ∂P ≤ ρ ^ 2 := by
      have heq : (fun ω ↦ (|Y ω + X ω| - 1) ^ 2) = fun ω ↦ (|X ω + Y ω| - 1) ^ 2 := by
        ext ω; rw [add_comm (Y ω) (X ω)]
      rwa [heq]
    have hbound := variance_right_le_of_two_point_concentration hindep.symm hY hX hρ0 hρ1
      hconc_YX (hYX_eq.symm ▸ hvar_pos) hY_large
    rw [hYX_eq] at hbound
    exact (min_le_left _ _).trans hbound

/-! ### One-large-summand variance bound -/

/-- Additivity of variance for partial sums of mutually independent square-integrable real random
variables. -/
private theorem variance_finset_sum_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hY : ∀ i, MemLp (Y i) 2 P) (s : Finset ι) :
    Var[fun ω ↦ ∑ i ∈ s, Y i ω; P] = ∑ i ∈ s, Var[Y i; P] := by
  have hfun : (fun ω ↦ ∑ i ∈ s, Y i ω) = ∑ i ∈ s, Y i := by
    ext ω; simp
  rw [hfun]
  exact IndepFun.variance_sum (fun i _ ↦ hY i) fun i _ j _ hij ↦ hindep.indepFun hij

/-- One-large-summand variance bound under two-point concentration: if $Y_1, \ldots, Y_n$ are
independent square-integrable real random variables whose sum $L = \sum_i Y_i$ satisfies
$\mathbb{E}[(|L| - 1)^2] \le \eta \le 1$ and $\mathrm{Var}(L) > 0$, then some coordinate $k$
satisfies $\mathrm{Var}(\sum_{i \neq k} Y_i) \le 1600 \eta / \mathrm{Var}(L)$. -/
theorem exists_erase_variance_le_of_two_point_concentration {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ} (hindep : iIndepFun Y P) (hY : ∀ i, MemLp (Y i) 2 P)
    {η : ℝ} (hη1 : η ≤ 1)
    (hconc : ∫ ω, (|∑ i : ι, Y i ω| - 1) ^ 2 ∂P ≤ η)
    (hvar_pos : 0 < Var[fun ω ↦ ∑ i : ι, Y i ω; P]) :
    ∃ k : ι,
      Var[fun ω ↦ ∑ i ∈ Finset.univ.erase k, Y i ω; P] ≤
        1600 * η / Var[fun ω ↦ ∑ i : ι, Y i ω; P] := by
  classical
  set L : Ω → ℝ := fun ω ↦ ∑ i : ι, Y i ω
  set V := Var[L; P]
  set K := 800 * η / V
  have hη0 : 0 ≤ η :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans hconc
  have hK0 : 0 ≤ K := div_nonneg (by positivity) hvar_pos.le
  have hne_ι : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hL0 : L = 0 := by ext ω; simp [L]
    have hV0 : V = 0 := by simp [V, hL0]
    linarith
  have hV_sum : V = ∑ i ∈ (Finset.univ : Finset ι), Var[Y i; P] :=
    variance_finset_sum_eq hindep hY Finset.univ
  rcases le_or_gt V K with hVK | hKV
  · obtain ⟨k₀⟩ := hne_ι
    refine ⟨k₀, ?_⟩
    have herase_le : ∑ i ∈ Finset.univ.erase k₀, Var[Y i; P] ≤ V := by
      rw [hV_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun i _ _ ↦ variance_nonneg _ _
    have hK_le : K ≤ 1600 * η / V := by
      dsimp [K]
      gcongr
      norm_num
    rw [variance_finset_sum_eq hindep hY]
    linarith
  · -- Choose a cardinality-minimal subset I ⊆ univ with Var(∑_{i ∈ I} Y_i) > K
    let ℱ : Finset (Finset ι) :=
      Finset.univ.filter fun I : Finset ι ↦ K < Var[fun ω ↦ ∑ i ∈ I, Y i ω; P]
    have huniv_mem : (Finset.univ : Finset ι) ∈ ℱ := by
      simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hKV
    obtain ⟨I, hI_mem, hI_min⟩ := Finset.exists_min_image ℱ Finset.card ⟨Finset.univ, huniv_mem⟩
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and] at hI_mem
    have hI_ne : I.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have h0 : Var[fun ω ↦ ∑ i ∈ (∅ : Finset ι), Y i ω; P] = 0 := by
        rw [variance_finset_sum_eq hindep hY ∅, Finset.sum_empty]
      linarith
    obtain ⟨k, hk⟩ := hI_ne
    refine ⟨k, ?_⟩
    have herase_le_K : Var[fun ω ↦ ∑ i ∈ I.erase k, Y i ω; P] ≤ K := by
      by_contra hgt
      push Not at hgt
      have hmem_erase : I.erase k ∈ ℱ := by
        simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgt
      have hcard_lt : (I.erase k).card < I.card := Finset.card_erase_lt_of_mem hk
      exact not_le_of_gt hcard_lt (hI_min (I.erase k) hmem_erase)
    -- Apply Claim 1 to X_I = ∑_{i ∈ I} Y_i and Y_c = ∑_{i ∈ Iᶜ} Y_i
    let XI : Ω → ℝ := fun ω ↦ ∑ i ∈ I, Y i ω
    let Yc : Ω → ℝ := fun ω ↦ ∑ i ∈ Iᶜ, Y i ω
    have hXI_lp : MemLp XI 2 P := memLp_finsetSum I fun i _ ↦ hY i
    have hYc_lp : MemLp Yc 2 P := memLp_finsetSum Iᶜ fun i _ ↦ hY i
    have hindep_split : IndepFun XI Yc P :=
      PaperLib.ProbabilityTheory.indepFun_finset_sum hindep (fun i ↦ (hY i).aemeasurable)
        disjoint_compl_right
    have hadd_eq : XI + Yc = L := by
      ext ω
      simp only [Pi.add_apply, XI, Yc, L]
      exact Finset.sum_add_sum_compl I fun i ↦ Y i ω
    set ρ := Real.sqrt η
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg η
    have hρ1 : ρ ≤ 1 := by
      calc Real.sqrt η ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hη1
        _ = 1 := Real.sqrt_one
    have hρ2 : ρ ^ 2 = η := Real.sq_sqrt hη0
    have hconc_split : ∫ ω, (|XI ω + Yc ω| - 1) ^ 2 ∂P ≤ ρ ^ 2 := by
      have heq : (fun ω ↦ (|XI ω + Yc ω| - 1) ^ 2) = fun ω ↦ (|L ω| - 1) ^ 2 := by
        ext ω
        have hpt : XI ω + Yc ω = L ω := congr_fun hadd_eq ω
        rw [hpt]
      rw [heq, hρ2]
      exact hconc
    have hcl1 := min_variance_le_of_two_point_concentration hindep_split hXI_lp hYc_lp
      hρ0 hρ1 hconc_split (hadd_eq.symm ▸ hvar_pos)
    rw [hadd_eq, hρ2] at hcl1
    have hYc_le_K : Var[Yc; P] ≤ K := by
      rcases min_cases (Var[XI; P]) (Var[Yc; P]) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hcl1
        linarith
      · rwa [hmin] at hcl1
    -- Combine univ.erase k = (I.erase k) ∪ Iᶜ
    have hdisj : Disjoint (I.erase k) Iᶜ :=
      Disjoint.mono_left (Finset.erase_subset k I) disjoint_compl_right
    have hunion : I.erase k ∪ Iᶜ = Finset.univ.erase k := by
      ext i
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
      constructor
      · rintro (⟨hik, _⟩ | hiI)
        · exact hik
        · rintro rfl; exact hiI hk
      · intro hik
        by_cases hiI : i ∈ I
        · exact Or.inl ⟨hik, hiI⟩
        · exact Or.inr hiI
    rw [variance_finset_sum_eq hindep hY (Finset.univ.erase k), ← hunion,
      Finset.sum_union hdisj, ← variance_finset_sum_eq hindep hY (I.erase k),
      ← variance_finset_sum_eq hindep hY Iᶜ]
    have h2K : K + K = 1600 * η / V := by
      dsimp [K]
      ring
    linarith

end Papers.arxiv_2607_26871
