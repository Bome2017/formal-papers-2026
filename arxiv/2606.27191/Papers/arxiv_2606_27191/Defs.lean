module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Terence L. J. Harris, Pertti Mattila, "On
   the parabolic Hausdorff dimension of orthogonal projections", arXiv:2606.27191,
   https://arxiv.org/abs/2606.27191. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Parabolic Space, Parabolic Metric, Diameter, Dimension, and Dilations

Core coordinate, metric, and scaling definitions for parabolic space $\mathbb{P}^n = \mathbb{R}^n
\times \mathbb{R}$ (modeled on `EuclideanSpace ℝ (Fin (n + 1))` for direct compatibility with
Euclidean orthogonality, Grassmannian Haar measures, and Hausdorff dimension), the parabolic gauge
and metric space `ParabolicSpace n`, parabolic Hausdorff dimension `parabolicDim`, and anisotropic
parabolic dilations `parabolicDilate` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_27191.spatialPart`, `Papers.arxiv_2606_27191.timePart`,
  `Papers.arxiv_2606_27191.spatialIncl`, `Papers.arxiv_2606_27191.verticalUnit`,
  `Papers.arxiv_2606_27191.mkSpaceTime`: coordinate splitting between `EuclideanSpace ℝ (Fin n)`
  and `ℝ` inside `EuclideanSpace ℝ (Fin (n + 1))`.
- `Papers.arxiv_2606_27191.parabolicNorm`, `Papers.arxiv_2606_27191.ParabolicSpace`,
  `Papers.arxiv_2606_27191.toParabolic`, `Papers.arxiv_2606_27191.parabolicBall`,
  `Papers.arxiv_2606_27191.parabolicClosedBall`, `Papers.arxiv_2606_27191.parabolicDiam`,
  `Papers.arxiv_2606_27191.parabolicEDiam`, `Papers.arxiv_2606_27191.parabolicDim`,
  `Papers.arxiv_2606_27191.parabolicDilate`: parabolic gauge $\|(x, t)\| = \sqrt{|x|^2 + |t|}$,
  metric space `ParabolicSpace n`, canonical homeomorphism `toParabolic`, parabolic balls,
  diameter, Hausdorff dimension, and dilations.

## Source correspondence

- `main.tex` (`arXiv:2606.27191`):
  - Section 1 (`lines 154–159`) & Section 2 (`\label{Preli}`, `lines 211–228`): parabolic norm,
    metric, balls, diameter, and parabolic Hausdorff dimension.
  - Section 4 (`\label{Projections onto homogeneous subspaces}`, `lines 372–379`): parabolic
    dilations $(x, t) \mapsto (r x, r^2 t)$ and horizontal projection $\pi$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_27191

open MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans (abs_of_nonneg hb ▸ sq_le_sq.mp h)

/-! ### 1. Spatial and Vertical Coordinate Splitting on `ℝ^n × ℝ ≃ ℝ^{n + 1}` -/

section Coordinates

/-- Continuous linear projection $\pi \colon \mathbb{R}^{n+1} \to \mathbb{R}^n$ onto the first $n$
spatial coordinates. -/
def spatialPart {n : ℕ} :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun i : Fin n ↦ p.ofLp (Fin.castSucc i)
      map_add' := fun p q ↦ by ext i; simp
      map_smul' := fun c p ↦ by ext i; simp }

/-- Unfolding identity for `spatialPart` on `ofLp` coordinates. -/
theorem spatialPart_def {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (spatialPart p).ofLp i = p.ofLp (Fin.castSucc i) := by rfl

/-- Evaluation of `spatialPart` at coordinate `i : Fin n`. -/
@[simp, grind =]
theorem spatialPart_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    (spatialPart p).ofLp i = p.ofLp (Fin.castSucc i) := by rfl

/-- Continuous linear functional extracting the vertical (time) coordinate $p_n \in \mathbb{R}$
of $p \in \mathbb{R}^{n+1}$. -/
def timePart {n : ℕ} : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last n)

/-- Unfolding identity for `timePart`. -/
theorem timePart_def {n : ℕ} :
    timePart (n := n) = EuclideanSpace.proj (Fin.last n) := by rfl

/-- Evaluation of `timePart` at the last coordinate `Fin.last n`. -/
theorem timePart_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    timePart p = p.ofLp (Fin.last n) := by rfl

/-- Linear isometric inclusion $\mathbb{R}^n \hookrightarrow \mathbb{R}^{n+1}$ sending $x$ to
$(x, 0)$ in the horizontal hyperplane $H_n$. -/
def spatialIncl {n : ℕ} :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun x := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 0)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp

/-- Unfolding identity for `spatialIncl`. -/
theorem spatialIncl_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    spatialIncl x = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x.ofLp 0) := by rfl

/-- Spatial coordinates of `spatialIncl x`. -/
@[simp, grind =]
theorem spatialIncl_apply_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (spatialIncl x).ofLp (Fin.castSucc i) = x.ofLp i := by
  simp [spatialIncl]

/-- Vertical coordinate of `spatialIncl x` vanishes. -/
@[simp, grind =]
theorem spatialIncl_apply_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (spatialIncl x).ofLp (Fin.last n) = 0 := by
  simp [spatialIncl]

/-- The vertical unit basis vector $e^v = (0, 1) \in \mathbb{R}^n \times \mathbb{R}$. -/
def verticalUnit (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) 1

/-- Unfolding identity for `verticalUnit`. -/
theorem verticalUnit_def (n : ℕ) :
    verticalUnit n = EuclideanSpace.single (Fin.last n) 1 := by rfl

/-- Spatial coordinates of `verticalUnit n` vanish. -/
@[simp, grind =]
theorem verticalUnit_apply_castSucc (n : ℕ) (i : Fin n) :
    (verticalUnit n).ofLp (Fin.castSucc i) = 0 := by
  simp [verticalUnit, (Fin.castSucc_lt_last i).ne]

/-- Last coordinate of `verticalUnit n` is `1`. -/
@[simp, grind =]
theorem verticalUnit_apply_last (n : ℕ) :
    (verticalUnit n).ofLp (Fin.last n) = 1 := by
  simp [verticalUnit]

/-- `verticalUnit n` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_verticalUnit (n : ℕ) : ‖verticalUnit n‖ = 1 := by
  simp [verticalUnit]

/-- Spatial projection of `verticalUnit n` is `0`. -/
@[simp, grind =]
theorem spatialPart_verticalUnit (n : ℕ) : spatialPart (verticalUnit n) = 0 := by
  ext i
  simp

/-- Vertical coordinate of `verticalUnit n` is `1`. -/
@[simp, grind =]
theorem timePart_verticalUnit (n : ℕ) : timePart (verticalUnit n) = 1 := by
  simp [timePart_apply]

/-- `spatialPart` is a left inverse to `spatialIncl`. -/
@[simp, grind =]
theorem spatialPart_spatialIncl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    spatialPart (spatialIncl x) = x := by
  ext i; simp

/-- `timePart` vanishes on `spatialIncl x`. -/
@[simp, grind =]
theorem timePart_spatialIncl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    timePart (spatialIncl x) = 0 := by
  simp [timePart_apply]

/-- Assembles $(x, t) \in \mathbb{R}^n \times \mathbb{R}$ into a point of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def mkSpaceTime {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  spatialIncl x + t • verticalUnit n

/-- Unfolding identity for `mkSpaceTime`. -/
theorem mkSpaceTime_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    mkSpaceTime x t = spatialIncl x + t • verticalUnit n := by rfl

/-- Spatial part of `mkSpaceTime x t`. -/
@[simp, grind =]
theorem spatialPart_mkSpaceTime {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    spatialPart (mkSpaceTime x t) = x := by
  simp [mkSpaceTime]

/-- Time part of `mkSpaceTime x t`. -/
@[simp, grind =]
theorem timePart_mkSpaceTime {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    timePart (mkSpaceTime x t) = t := by
  simp [mkSpaceTime]

/-- `mkSpaceTime 0 0` is the origin. -/
@[simp, grind =]
theorem mkSpaceTime_zero {n : ℕ} : mkSpaceTime (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  simp [mkSpaceTime]

/-- Additivity of `mkSpaceTime`. -/
theorem mkSpaceTime_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (t u : ℝ) :
    mkSpaceTime (x + y) (t + u) = mkSpaceTime x t + mkSpaceTime y u := by
  simp only [mkSpaceTime, map_add, add_smul]
  abel

/-- Subtraction formula for `mkSpaceTime`. -/
theorem mkSpaceTime_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (t u : ℝ) :
    mkSpaceTime (x - y) (t - u) = mkSpaceTime x t - mkSpaceTime y u := by
  simp only [mkSpaceTime, map_sub, sub_smul]
  abel

/-- Scalar multiplication formula for `mkSpaceTime`. -/
theorem mkSpaceTime_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    mkSpaceTime (c • x) (c * t) = c • mkSpaceTime x t := by
  simp [mkSpaceTime, smul_add, mul_smul]

/-- Reassembling `spatialPart p` and `timePart p` recovers `p`. -/
@[simp, grind =]
theorem mkSpaceTime_spatialPart_timePart {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    mkSpaceTime (spatialPart p) (timePart p) = p := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [mkSpaceTime, timePart_apply]
  · simp [mkSpaceTime]

/-- Euclidean inner-product decomposition $\langle p, q \rangle = \langle x, y \rangle + t u$. -/
theorem inner_eq_spatial_add_time {n : ℕ} (p q : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪p, q⟫_ℝ = ⟪spatialPart p, spatialPart q⟫_ℝ + timePart p * timePart q := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    spatialPart_apply, timePart_apply, mul_comm]

/-- Squared Euclidean norm decomposition $|p|^2 = |x|^2 + t^2$. -/
theorem norm_sq_eq_spatial_add_time {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖p‖ ^ 2 = ‖spatialPart p‖ ^ 2 + (timePart p) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_castSucc]
  simp [timePart_apply]

/-- `spatialPart` is norm-nonincreasing with respect to the Euclidean norm. -/
theorem norm_spatialPart_le {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖spatialPart p‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq (norm_nonneg p) ?_
  rw [norm_sq_eq_spatial_add_time]
  linarith [sq_nonneg (timePart p)]

/-- `|timePart p|` is bounded by the Euclidean norm `‖p‖`. -/
theorem abs_timePart_le {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    |timePart p| ≤ ‖p‖ := by
  refine le_of_sq_le_sq (norm_nonneg p) ?_
  rw [sq_abs, norm_sq_eq_spatial_add_time]
  linarith [sq_nonneg ‖spatialPart p‖]

/-- `spatialIncl x` is orthogonal to `verticalUnit n`. -/
theorem inner_spatialIncl_verticalUnit {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ⟪spatialIncl x, verticalUnit n⟫_ℝ = 0 := by
  rw [inner_eq_spatial_add_time]
  simp

/-- Inner product with `verticalUnit n` on the right extracts `timePart p`. -/
@[simp]
theorem inner_verticalUnit_right {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪p, verticalUnit n⟫_ℝ = timePart p := by
  rw [inner_eq_spatial_add_time]
  simp

/-- Inner product with `verticalUnit n` on the left extracts `timePart p`. -/
@[simp]
theorem inner_verticalUnit_left {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪verticalUnit n, p⟫_ℝ = timePart p := by
  rw [real_inner_comm, inner_verticalUnit_right]

end Coordinates

/-! ### 2. Parabolic Norm, Metric Space `ParabolicSpace n`, Diameter, Dimension, and Dilations -/

section ParabolicMetric

/-- The parabolic gauge (homogeneous norm) $\|(x, t)\| = \sqrt{|x|^2 + |t|}$ on
$\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$. -/
def parabolicNorm {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  √(‖spatialPart p‖ ^ 2 + |timePart p|)

/-- Unfolding identity for `parabolicNorm`. -/
theorem parabolicNorm_def {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicNorm p = √(‖spatialPart p‖ ^ 2 + |timePart p|) := by rfl

/-- Parabolic norm of `mkSpaceTime x t`. -/
@[simp, grind =]
theorem parabolicNorm_mkSpaceTime {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    parabolicNorm (mkSpaceTime x t) = √(‖x‖ ^ 2 + |t|) := by
  simp only [parabolicNorm, spatialPart_mkSpaceTime, timePart_mkSpaceTime]

/-- Parabolic norm of the origin is `0`. -/
@[simp, grind =]
theorem parabolicNorm_zero (n : ℕ) :
    parabolicNorm (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  simp [parabolicNorm]

/-- Symmetry `parabolicNorm (-p) = parabolicNorm p`. -/
@[simp, grind =]
theorem parabolicNorm_neg {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicNorm (-p) = parabolicNorm p := by
  simp [parabolicNorm]

/-- Nonnegativity of `parabolicNorm`. -/
theorem parabolicNorm_nonneg {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ parabolicNorm p :=
  Real.sqrt_nonneg _

/-- Squared parabolic norm formula $\|p\|^2 = |x|^2 + |t|$. -/
theorem parabolicNorm_sq {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicNorm p ^ 2 = ‖spatialPart p‖ ^ 2 + |timePart p| :=
  Real.sq_sqrt (by positivity)

/-- Spatial Euclidean norm is bounded by `parabolicNorm`. -/
theorem norm_spatialPart_le_parabolicNorm {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖spatialPart p‖ ≤ parabolicNorm p := by
  refine le_of_sq_le_sq (parabolicNorm_nonneg p) ?_
  rw [parabolicNorm_sq]
  linarith [abs_nonneg (timePart p)]

/-- Vertical displacement `|timePart p|` is bounded by `parabolicNorm p ^ 2`. -/
theorem abs_timePart_le_parabolicNorm_sq {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    |timePart p| ≤ parabolicNorm p ^ 2 := by
  rw [parabolicNorm_sq]
  linarith [sq_nonneg ‖spatialPart p‖]

/-- `parabolicNorm p = 0` if and only if `p = 0`. -/
@[simp]
theorem parabolicNorm_eq_zero_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))} :
    parabolicNorm p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ‖spatialPart p‖ ^ 2 + |timePart p| = 0 := by
    have := congrArg (· ^ 2) h
    simpa [parabolicNorm_sq] using this
  have hx : spatialPart p = 0 := by
    have hx0 : ‖spatialPart p‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖spatialPart p‖, abs_nonneg (timePart p)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
  have ht : timePart p = 0 :=
    abs_eq_zero.mp (by linarith [sq_nonneg ‖spatialPart p‖, abs_nonneg (timePart p)])
  rw [← mkSpaceTime_spatialPart_timePart p, hx, ht, mkSpaceTime_zero]

/-- Triangle inequality $\|p + q\| \le \|p\| + \|q\|$ for `parabolicNorm`. -/
theorem parabolicNorm_add_le {n : ℕ} (p q : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicNorm (p + q) ≤ parabolicNorm p + parabolicNorm q := by
  have hnonneg : 0 ≤ parabolicNorm p + parabolicNorm q :=
    add_nonneg (parabolicNorm_nonneg p) (parabolicNorm_nonneg q)
  refine le_of_sq_le_sq hnonneg ?_
  have hx : ‖spatialPart (p + q)‖ ≤ ‖spatialPart p‖ + ‖spatialPart q‖ := by
    rw [map_add]; exact norm_add_le _ _
  have hx_sq : ‖spatialPart (p + q)‖ ^ 2 ≤ (‖spatialPart p‖ + ‖spatialPart q‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hx 2
  have ht : |timePart (p + q)| ≤ |timePart p| + |timePart q| := by
    rw [map_add]; exact abs_add_le _ _
  have hprod : ‖spatialPart p‖ * ‖spatialPart q‖ ≤ parabolicNorm p * parabolicNorm q :=
    mul_le_mul (norm_spatialPart_le_parabolicNorm p) (norm_spatialPart_le_parabolicNorm q)
      (norm_nonneg _) (parabolicNorm_nonneg p)
  calc parabolicNorm (p + q) ^ 2
      = ‖spatialPart (p + q)‖ ^ 2 + |timePart (p + q)| := parabolicNorm_sq _
    _ ≤ (‖spatialPart p‖ + ‖spatialPart q‖) ^ 2 + (|timePart p| + |timePart q|) :=
        add_le_add hx_sq ht
    _ = (‖spatialPart p‖ ^ 2 + |timePart p|) + (‖spatialPart q‖ ^ 2 + |timePart q|) +
          2 * (‖spatialPart p‖ * ‖spatialPart q‖) := by ring
    _ = parabolicNorm p ^ 2 + parabolicNorm q ^ 2 + 2 * (‖spatialPart p‖ * ‖spatialPart q‖) := by
        rw [parabolicNorm_sq p, parabolicNorm_sq q]
    _ ≤ parabolicNorm p ^ 2 + parabolicNorm q ^ 2 + 2 * (parabolicNorm p * parabolicNorm q) := by
        linarith
    _ = (parabolicNorm p + parabolicNorm q) ^ 2 := by ring

/-- `parabolicNorm` is continuous with respect to the Euclidean topology. -/
@[continuity, fun_prop]
theorem continuous_parabolicNorm (n : ℕ) :
    Continuous (parabolicNorm (n := n)) := by
  unfold parabolicNorm
  fun_prop

/-- Parabolic space $\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$ equipped with the parabolic
metric $d(p, q) = \sqrt{|x - y|^2 + |t - u|}$. -/
@[ext]
structure ParabolicSpace (n : ℕ) where
  /-- Wraps a Euclidean point of $\mathbb{R}^{n+1}$ into $\mathbb{P}^n$. -/
  ofEuclid ::
  /-- Underlying point in `EuclideanSpace ℝ (Fin (n + 1))`. -/
  toEuclid : EuclideanSpace ℝ (Fin (n + 1))

/-- Metric space structure on `ParabolicSpace n` induced by `parabolicNorm`. -/
instance instMetricSpaceParabolicSpace (n : ℕ) : MetricSpace (ParabolicSpace n) where
  dist p q := parabolicNorm (p.toEuclid - q.toEuclid)
  dist_self p := by simp
  dist_comm p q := by
    show parabolicNorm (p.toEuclid - q.toEuclid) = parabolicNorm (q.toEuclid - p.toEuclid)
    rw [← neg_sub, parabolicNorm_neg]
  dist_triangle p q r := by
    show parabolicNorm (p.toEuclid - r.toEuclid) ≤
      parabolicNorm (p.toEuclid - q.toEuclid) + parabolicNorm (q.toEuclid - r.toEuclid)
    have hsub : p.toEuclid - r.toEuclid =
        (p.toEuclid - q.toEuclid) + (q.toEuclid - r.toEuclid) := by abel
    rw [hsub]
    exact parabolicNorm_add_le _ _
  eq_of_dist_eq_zero {p q} h := by
    ext1
    exact sub_eq_zero.mp (parabolicNorm_eq_zero_iff.mp h)

/-- Parabolic distance formula on `ParabolicSpace n`. -/
theorem dist_parabolicSpace_def {n : ℕ} (p q : ParabolicSpace n) :
    dist p q = parabolicNorm (p.toEuclid - q.toEuclid) := by rfl

/-- Parabolic distance between `ofEuclid p` and `ofEuclid q`. -/
@[simp, grind =]
theorem dist_ofEuclid {n : ℕ} (p q : EuclideanSpace ℝ (Fin (n + 1))) :
    dist (ParabolicSpace.ofEuclid p) (ParabolicSpace.ofEuclid q) = parabolicNorm (p - q) := by rfl

private lemma norm_le_parabolicNorm_of_le_one {n : ℕ} {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : parabolicNorm p ≤ 1) : ‖p‖ ≤ parabolicNorm p := by
  have ht1 : |timePart p| ≤ 1 := by
    have := abs_timePart_le_parabolicNorm_sq p
    nlinarith [parabolicNorm_nonneg p]
  have ht_sq : (timePart p) ^ 2 ≤ |timePart p| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (timePart p)]
  refine le_of_sq_le_sq (parabolicNorm_nonneg p) ?_
  rw [norm_sq_eq_spatial_add_time, parabolicNorm_sq]
  linarith

private lemma parabolicNorm_le_two_sqrt_norm_of_le_one {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : ‖p‖ ≤ 1) :
    parabolicNorm p ≤ 2 * √‖p‖ := by
  have hx : ‖spatialPart p‖ ≤ ‖p‖ := norm_spatialPart_le p
  have hx1 : ‖spatialPart p‖ ≤ 1 := hx.trans hp
  have hx_sq : ‖spatialPart p‖ ^ 2 ≤ ‖p‖ := by nlinarith [norm_nonneg (spatialPart p)]
  have ht : |timePart p| ≤ ‖p‖ := abs_timePart_le p
  refine le_of_sq_le_sq (by positivity) ?_
  rw [parabolicNorm_sq, mul_pow, Real.sq_sqrt (norm_nonneg p)]
  nlinarith

/-- The identity map is a homeomorphism between `EuclideanSpace ℝ (Fin (n + 1))` and
`ParabolicSpace n`: Euclidean and parabolic metrics induce the same topology. -/
def toParabolic (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ ParabolicSpace n where
  toFun := ParabolicSpace.ofEuclid
  invFun := ParabolicSpace.toEuclid
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨min 1 ((ε / 3) ^ 2), by positivity, fun y hy ↦ ?_⟩
    rw [dist_ofEuclid]
    have hle1 : ‖y - x‖ ≤ 1 := by
      rw [← dist_eq_norm]; exact hy.le.trans (min_le_left _ _)
    have hlt_sq : ‖y - x‖ < (ε / 3) ^ 2 := by
      rw [← dist_eq_norm]; exact hy.trans_le (min_le_right _ _)
    have hsqrt : √‖y - x‖ ≤ ε / 3 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / 3)]
      exact Real.sqrt_le_sqrt hlt_sq.le
    linarith [parabolicNorm_le_two_sqrt_norm_of_le_one hle1]
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun y hy ↦ ?_⟩
    have hle1 : parabolicNorm (y.toEuclid - x.toEuclid) ≤ 1 :=
      (hy.trans_le (min_le_left _ _)).le
    have hltε : parabolicNorm (y.toEuclid - x.toEuclid) < ε :=
      hy.trans_le (min_le_right _ _)
    rw [dist_eq_norm]
    exact (norm_le_parabolicNorm_of_le_one hle1).trans_lt hltε

/-- Unfolding identity for `toParabolic`. -/
theorem toParabolic_def (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    toParabolic n p = ParabolicSpace.ofEuclid p := by rfl

/-- `toEuclid` of `toParabolic n p` is `p`. -/
@[simp, grind =]
theorem toEuclid_toParabolic {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    (toParabolic n p).toEuclid = p := by rfl

/-- Inverse of `toParabolic n` extracts `toEuclid`. -/
@[simp, grind =]
theorem toParabolic_symm_apply {n : ℕ} (p : ParabolicSpace n) :
    (toParabolic n).symm p = p.toEuclid := by rfl

/-- Distance between `toParabolic n p` and `toParabolic n q`. -/
@[simp, grind =]
theorem dist_toParabolic {n : ℕ} (p q : EuclideanSpace ℝ (Fin (n + 1))) :
    dist (toParabolic n p) (toParabolic n q) = parabolicNorm (p - q) := by rfl

/-- Borel measurable space on `ParabolicSpace n`. -/
instance instMeasurableSpaceParabolicSpace (n : ℕ) : MeasurableSpace (ParabolicSpace n) :=
  borel (ParabolicSpace n)

/-- `ParabolicSpace n` is a Borel space. -/
instance instBorelSpaceParabolicSpace (n : ℕ) : BorelSpace (ParabolicSpace n) := ⟨rfl⟩

/-- `ParabolicSpace n` has second-countable topology via `toParabolic n`. -/
instance instSecondCountableTopologyParabolicSpace (n : ℕ) :
    SecondCountableTopology (ParabolicSpace n) :=
  (toParabolic n).symm.secondCountableTopology

/-- `ParabolicSpace n` is a proper metric space: closed parabolic balls are compact. -/
instance instProperSpaceParabolicSpace (n : ℕ) : ProperSpace (ParabolicSpace n) where
  isCompact_closedBall x r := by
    by_cases hr : r < 0
    · rw [Metric.closedBall_eq_empty.mpr hr]
      exact isCompact_empty
    push Not at hr
    let M : ℝ := max r (r ^ 2)
    let R : ℝ := 2 * M + 1
    have hM0 : 0 ≤ M := hr.trans (le_max_left _ _)
    have hsub : closedBall x r ⊆ (toParabolic n) '' closedBall x.toEuclid R := by
      intro y hy
      refine ⟨y.toEuclid, ?_, rfl⟩
      rw [mem_closedBall, dist_parabolicSpace_def] at hy
      rw [mem_closedBall, dist_eq_norm]
      have hx_sp : ‖spatialPart (y.toEuclid - x.toEuclid)‖ ≤ r :=
        (norm_spatialPart_le_parabolicNorm _).trans hy
      have ht_sp : |timePart (y.toEuclid - x.toEuclid)| ≤ r ^ 2 :=
        (abs_timePart_le_parabolicNorm_sq _).trans
          (pow_le_pow_left₀ (parabolicNorm_nonneg _) hy 2)
      have hsq : ‖y.toEuclid - x.toEuclid‖ ^ 2 ≤ R ^ 2 := by
        rw [norm_sq_eq_spatial_add_time]
        have h1 : ‖spatialPart (y.toEuclid - x.toEuclid)‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hx_sp.trans (le_max_left _ _)) 2
        have h2 : (timePart (y.toEuclid - x.toEuclid)) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (ht_sp.trans (le_max_right _ _)) 2
        dsimp [R]
        nlinarith
      exact le_of_sq_le_sq (by dsimp [R]; positivity) hsq
    exact IsCompact.of_isClosed_subset
      ((isCompact_closedBall x.toEuclid R).image (toParabolic n).continuous)
      isClosed_closedBall hsub

/-- Open parabolic ball $B(p, r) = \{q \in \mathbb{P}^n : \|q - p\| < r\}$. -/
def parabolicBall {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {q | parabolicNorm (q - p) < r}

/-- Unfolding identity for `parabolicBall`. -/
theorem parabolicBall_def {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    parabolicBall p r = {q | parabolicNorm (q - p) < r} := by rfl

/-- Membership characterization for `parabolicBall`. -/
@[simp, grind =]
theorem mem_parabolicBall_iff {n : ℕ} {p q : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} :
    q ∈ parabolicBall p r ↔ parabolicNorm (q - p) < r := by rfl

/-- Preimage of a metric ball in `ParabolicSpace n` under `toParabolic n` is `parabolicBall`. -/
theorem preimage_toParabolic_ball {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    toParabolic n ⁻¹' Metric.ball (toParabolic n p) r = parabolicBall p r := by rfl

/-- Image of `parabolicBall p r` under `toParabolic n` is `Metric.ball (toParabolic n p) r`. -/
theorem image_toParabolic_parabolicBall {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    toParabolic n '' parabolicBall p r = Metric.ball (toParabolic n p) r := by
  rw [← preimage_toParabolic_ball, (toParabolic n).image_preimage]

/-- Openness of `parabolicBall` in the Euclidean topology. -/
theorem isOpen_parabolicBall {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    IsOpen (parabolicBall p r) :=
  isOpen_ball.preimage (toParabolic n).continuous

/-- Borel measurability of `parabolicBall`. -/
theorem measurableSet_parabolicBall {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    MeasurableSet (parabolicBall p r) :=
  (isOpen_parabolicBall p r).measurableSet

/-- Closed parabolic ball $\overline{B}(p, r) = \{q \in \mathbb{P}^n : \|q - p\| \le r\}$. -/
def parabolicClosedBall {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {q | parabolicNorm (q - p) ≤ r}

/-- Unfolding identity for `parabolicClosedBall`. -/
theorem parabolicClosedBall_def {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    parabolicClosedBall p r = {q | parabolicNorm (q - p) ≤ r} := by rfl

/-- Membership characterization for `parabolicClosedBall`. -/
@[simp, grind =]
theorem mem_parabolicClosedBall_iff {n : ℕ} {p q : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} :
    q ∈ parabolicClosedBall p r ↔ parabolicNorm (q - p) ≤ r := by rfl

/-- Image of `parabolicClosedBall p r` under `toParabolic n` is `Metric.closedBall`. -/
theorem image_toParabolic_parabolicClosedBall {n : ℕ}
    (p : EuclideanSpace ℝ (Fin (n + 1))) (r : ℝ) :
    toParabolic n '' parabolicClosedBall p r = Metric.closedBall (toParabolic n p) r := by
  change toParabolic n '' (toParabolic n ⁻¹' Metric.closedBall (toParabolic n p) r) = _
  exact (toParabolic n).image_preimage _

/-- Parabolic diameter $d(A)$ of a subset $A \subseteq \mathbb{P}^n$. -/
def parabolicDiam {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ :=
  Metric.diam (toParabolic n '' A)

/-- Unfolding identity for `parabolicDiam`. -/
theorem parabolicDiam_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDiam A = Metric.diam (toParabolic n '' A) := by rfl

/-- Extended parabolic diameter $\mathrm{ediam}(A) \in [0, \infty]$ of
$A \subseteq \mathbb{P}^n$. -/
def parabolicEDiam {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ≥0∞ :=
  Metric.ediam (toParabolic n '' A)

/-- Unfolding identity for `parabolicEDiam`. -/
theorem parabolicEDiam_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicEDiam A = Metric.ediam (toParabolic n '' A) := by rfl

/-- Parabolic diameter of the empty set is `0`. -/
@[simp]
theorem parabolicDiam_empty (n : ℕ) :
    parabolicDiam (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  simp [parabolicDiam]

/-- Extended parabolic diameter of the empty set is `0`. -/
@[simp]
theorem parabolicEDiam_empty (n : ℕ) :
    parabolicEDiam (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  simp [parabolicEDiam]

/-- Nonnegativity of `parabolicDiam`. -/
theorem parabolicDiam_nonneg {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    0 ≤ parabolicDiam A :=
  Metric.diam_nonneg

/-- Parabolic Hausdorff dimension $\dim A \in [0, \infty]$ of a subset
$A \subseteq \mathbb{P}^n$. -/
def parabolicDim {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) : ℝ≥0∞ :=
  dimH (toParabolic n '' A)

/-- Unfolding identity for `parabolicDim`. -/
theorem parabolicDim_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim A = dimH (toParabolic n '' A) := by rfl

/-- Parabolic Hausdorff dimension of the empty set is `0`. -/
@[simp, grind =]
theorem parabolicDim_empty (n : ℕ) :
    parabolicDim (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  simp [parabolicDim]

/-- Parabolic Hausdorff dimension of a singleton is `0`. -/
@[simp, grind =]
theorem parabolicDim_singleton {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicDim ({p} : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by
  simp [parabolicDim]

/-- Monotonicity of `parabolicDim` with respect to set inclusion. -/
theorem parabolicDim_mono {n : ℕ} {A B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (h : A ⊆ B) :
    parabolicDim A ≤ parabolicDim B :=
  dimH_mono (image_mono h)

/-- Countable union stability of `parabolicDim`. -/
theorem parabolicDim_iUnion {n : ℕ} {ι : Type*} [Countable ι]
    (A : ι → Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim (⋃ i, A i) = ⨆ i, parabolicDim (A i) := by
  rw [parabolicDim_def, image_iUnion, dimH_iUnion]
  rfl

/-- Binary union formula for `parabolicDim`. -/
theorem parabolicDim_union {n : ℕ} (A B : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim (A ∪ B) = max (parabolicDim A) (parabolicDim B) := by
  rw [parabolicDim_def, image_union, dimH_union]
  rfl

/-- Anisotropic parabolic dilation $\delta_r(x, t) = (r x, r^2 t)$ on $\mathbb{P}^n$. -/
def parabolicDilate {n : ℕ} (r : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  r • (spatialIncl.toContinuousLinearMap.comp spatialPart) +
    (r ^ 2) • (ContinuousLinearMap.smulRight timePart (verticalUnit n))

/-- Explicit coordinate formula for `parabolicDilate`. -/
theorem parabolicDilate_def {n : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicDilate r p = mkSpaceTime (r • spatialPart p) (r ^ 2 * timePart p) := by
  simp [parabolicDilate, mkSpaceTime, mul_smul]

/-- Spatial coordinate of `parabolicDilate r p`. -/
@[simp, grind =]
theorem spatialPart_parabolicDilate {n : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    spatialPart (parabolicDilate r p) = r • spatialPart p := by
  rw [parabolicDilate_def, spatialPart_mkSpaceTime]

/-- Time coordinate of `parabolicDilate r p`. -/
@[simp, grind =]
theorem timePart_parabolicDilate {n : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    timePart (parabolicDilate r p) = r ^ 2 * timePart p := by
  rw [parabolicDilate_def, timePart_mkSpaceTime]

/-- Evaluation of `parabolicDilate r` on `mkSpaceTime x t`. -/
@[simp, grind =]
theorem parabolicDilate_mkSpaceTime {n : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    parabolicDilate r (mkSpaceTime x t) = mkSpaceTime (r • x) (r ^ 2 * t) := by
  rw [parabolicDilate_def, spatialPart_mkSpaceTime, timePart_mkSpaceTime]

/-- `parabolicDilate 1` is the identity map. -/
@[simp, grind =]
theorem parabolicDilate_one {n : ℕ} (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicDilate 1 p = p := by
  rw [parabolicDilate_def, one_smul, one_pow, one_mul, mkSpaceTime_spatialPart_timePart]

/-- Multiplicativity of `parabolicDilate` in the scaling parameter. -/
theorem parabolicDilate_mul {n : ℕ} (r s : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicDilate (r * s) p = parabolicDilate r (parabolicDilate s p) := by
  rw [parabolicDilate_def (r * s), parabolicDilate_def r, spatialPart_parabolicDilate,
    timePart_parabolicDilate, smul_smul]
  congr 1
  ring

/-- Homogeneity of `parabolicNorm` under `parabolicDilate`:
$\|\delta_r(p)\| = |r| \cdot \|p\|$. -/
@[simp, grind =]
theorem parabolicNorm_parabolicDilate {n : ℕ} (r : ℝ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    parabolicNorm (parabolicDilate r p) = |r| * parabolicNorm p := by
  rw [parabolicDilate_def, parabolicNorm_mkSpaceTime, norm_smul, Real.norm_eq_abs, mul_pow,
    abs_mul, abs_pow, sq_abs, ← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs,
    parabolicNorm_def]

/-- Parabolic dilations with $r \ne 0$ preserve `parabolicDim`. -/
theorem parabolicDim_image_parabolicDilate {n : ℕ} {r : ℝ} (hr : r ≠ 0)
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim (parabolicDilate r '' A) = parabolicDim A := by
  let f : ParabolicSpace n → ParabolicSpace n :=
    fun p ↦ toParabolic n (parabolicDilate r p.toEuclid)
  let g : ParabolicSpace n → ParabolicSpace n :=
    fun p ↦ toParabolic n (parabolicDilate r⁻¹ p.toEuclid)
  have hf_lip : LipschitzWith ⟨|r|, abs_nonneg r⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [f, dist_parabolicSpace_def, toEuclid_toParabolic, ← map_sub,
      parabolicNorm_parabolicDilate]
    exact le_rfl
  have hg_lip : LipschitzWith ⟨|r⁻¹|, abs_nonneg r⁻¹⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    simp only [g, dist_parabolicSpace_def, toEuclid_toParabolic, ← map_sub,
      parabolicNorm_parabolicDilate]
    exact le_rfl
  have himg : toParabolic n '' (parabolicDilate r '' A) = f '' (toParabolic n '' A) := by
    ext y
    simp [f, toParabolic_def]
  have hinv : g '' (f '' (toParabolic n '' A)) = toParabolic n '' A := by
    have hgf : g ∘ f = id := by
      ext p
      simp [f, g, toParabolic_def, ← parabolicDilate_mul, inv_mul_cancel₀ hr]
    rw [← image_comp, hgf, image_id]
  refine le_antisymm ?_ ?_
  · rw [parabolicDim_def (parabolicDilate r '' A), himg, parabolicDim_def]
    exact hf_lip.dimH_image_le _
  · rw [parabolicDim_def A, ← hinv, parabolicDim_def, himg]
    exact hg_lip.dimH_image_le _

/-- Parabolic translations preserve `parabolicDim`. -/
theorem parabolicDim_image_add_right {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1)))
    (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    parabolicDim ((· + v) '' A) = parabolicDim A := by
  let τ : ParabolicSpace n ≃ᵢ ParabolicSpace n :=
    { toFun := fun p ↦ toParabolic n (p.toEuclid + v)
      invFun := fun p ↦ toParabolic n (p.toEuclid - v)
      left_inv := fun p ↦ by ext1; simp
      right_inv := fun p ↦ by ext1; simp
      isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
        simp [dist_parabolicSpace_def, add_sub_add_right_eq_sub] }
  have himg : toParabolic n '' ((· + v) '' A) = τ '' (toParabolic n '' A) := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨toParabolic n a, mem_image_of_mem _ ha, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a + v, mem_image_of_mem _ ha, rfl⟩
  rw [parabolicDim_def, himg, τ.isometry.dimH_image, ← parabolicDim_def]

end ParabolicMetric

end Papers.arxiv_2606_27191
