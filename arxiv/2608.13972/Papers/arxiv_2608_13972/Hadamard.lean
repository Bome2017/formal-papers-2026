module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard Spaces, Busemann Functions, and Horospherically Convex Optimization

Formalizes Sections 2.2 and 2.3 of Hiroshi Hirai, *Horospherically convex optimization for
fractional subspace packing and its applications* (`arXiv:2608.13972`, `main.tex:390-512`) on
top of `Cslib.CompleteCAT0Space` (`CslibFrontier.Foundations.Geometry.CAT0.Toolkit`):

* Geodesic rays (`GeodesicRay`), Busemann functions (`busemannFn`), convergence of the defining
  limit, Lipschitz continuity, scaling laws, and the Euclidean formula (`eqn:Euclidean_view`).
* Fundamental Busemann–CAT(0) inequality `dist_ray_sq_le` in any complete CAT(0) (Hadamard) space.
* Geodesically convex subsets (`IsGeodesicallyConvex`) and nearest-point projection (`projConvex`).
* Busemann subgradients (`IsBusemannSubgradient`), horospherical convexity
  (`IsHorosphericallyConvex`), and the incremental Busemann subgradient method
  (`incrementalSubgradientSeq`).
* **Theorem 2.4 (`thm:incremental_subgradient`)**: unconditional convergence proof of the
  incremental Busemann subgradient method (Goodwin–Lewis–Genaro–Nicolae 2026, Theorem 6.4)
  under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2608_13972.GeodesicRay`: geodesic ray `γ : [0, ∞) → H` of speed `s_γ ≥ 0`.
* `Papers.arxiv_2608_13972.busemannFn`: Busemann function `b_γ : H → ℝ`.
* `Papers.arxiv_2608_13972.IsGeodesicallyConvex`, `projConvex`: geodesic convexity and
  nearest-point projection.
* `Papers.arxiv_2608_13972.IsBusemannSubgradient`, `IsHorosphericallyConvex`.
* `Papers.arxiv_2608_13972.incrementalSubgradientSeq`: iterates of Algorithm 2.

## Main results

* `Papers.arxiv_2608_13972.tendsto_busemannFn`: convergence of the defining Busemann limit.
* `Papers.arxiv_2608_13972.busemannFn_euclidean`: Euclidean formula `b_γ(x) = -⟪v, x - a⟫`.
* `Papers.arxiv_2608_13972.dist_ray_sq_le`: `d(y, γ(t))² ≤ d(y, γ(0))² + 2 t b_γ(y) + s² t²`.
* `Papers.arxiv_2608_13972.theorem_incremental_subgradient`: Theorem 2.4 convergence bound.
-/

public section

namespace Papers.arxiv_2608_13972

open Filter Topology Finset
open scoped InnerProductSpace

/-! ### Geodesic rays and Busemann functions (Section 2.2) -/

/-- A geodesic ray `γ : [0, ∞) → H` of speed `s_γ ≥ 0` in a metric space `H`
(`main.tex:423-425`). -/
@[ext]
structure GeodesicRay (H : Type*) [MetricSpace H] where
  /-- Point along the ray at parameter `t ≥ 0`. -/
  toFun : ℝ → H
  /-- Constant speed `s_γ ≥ 0`. -/
  speed : ℝ
  /-- Speed is nonnegative. -/
  speed_nonneg : 0 ≤ speed
  /-- Exact metric parametrization on `[0, ∞)`. -/
  dist_eq : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → dist (toFun s) (toFun t) = speed * |s - t|

namespace GeodesicRay

variable {H : Type*} [MetricSpace H]

instance : CoeFun (GeodesicRay H) (fun _ => ℝ → H) := ⟨GeodesicRay.toFun⟩

/-- The speed equals `dist (γ 0) (γ 1)`. -/
theorem speed_eq_dist_zero_one (γ : GeodesicRay H) : γ.speed = dist (γ 0) (γ 1) := by
  have h := γ.dist_eq 0 1 le_rfl zero_le_one
  simp [abs_of_neg (by norm_num : (-1 : ℝ) < 0)] at h
  exact h.symm

/-- Constant (zero-speed) geodesic ray at a point `x`. -/
def const (x : H) : GeodesicRay H where
  toFun _ := x
  speed := 0
  speed_nonneg := le_rfl
  dist_eq _ _ _ _ := by simp

@[simp] theorem const_apply (x : H) (t : ℝ) : const x t = x := by rfl
@[simp] theorem const_speed (x : H) : (const x).speed = 0 := by rfl

/-- Time-scaling `t ↦ γ (c * t)` of a geodesic ray by `c ≥ 0`. -/
def scale (γ : GeodesicRay H) {c : ℝ} (hc : 0 ≤ c) : GeodesicRay H where
  toFun t := γ (c * t)
  speed := c * γ.speed
  speed_nonneg := mul_nonneg hc γ.speed_nonneg
  dist_eq s t hs ht := by
    rw [γ.dist_eq (c * s) (c * t) (mul_nonneg hc hs) (mul_nonneg hc ht), ← mul_sub,
      abs_mul, abs_of_nonneg hc]
    ring

@[simp] theorem scale_apply (γ : GeodesicRay H) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    γ.scale hc t = γ (c * t) := by rfl
@[simp] theorem scale_speed (γ : GeodesicRay H) {c : ℝ} (hc : 0 ≤ c) :
    (γ.scale hc).speed = c * γ.speed := by rfl

/-- The affine ray `t ↦ a + t • v` in a normed real vector space is a geodesic ray of
speed `‖v‖`. -/
def affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) : GeodesicRay E where
  toFun t := a + t • v
  speed := ‖v‖
  speed_nonneg := norm_nonneg v
  dist_eq s t _ _ := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]

@[simp] theorem affine_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) (t : ℝ) : affine a v t = a + t • v := by rfl

@[simp] theorem affine_speed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) : (affine a v).speed = ‖v‖ := by rfl

/-- A geodesic ray of speed `0` is constant on `[0, ∞)`. -/
theorem apply_eq_zero_of_speed_eq_zero {γ : GeodesicRay H} (h0 : γ.speed = 0) {t : ℝ}
    (ht : 0 ≤ t) : γ t = γ 0 := by
  have h := γ.dist_eq t 0 ht le_rfl
  rw [h0, zero_mul] at h
  exact dist_eq_zero.mp h

end GeodesicRay

section Busemann

variable {H : Type*} [MetricSpace H]

/-- Auxiliary monotone function `u ↦ dist x (γ u) - γ.speed * u` on `[0, ∞)`. -/
private theorem busemann_antitone (γ : GeodesicRay H) (x : H) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    dist x (γ v) - γ.speed * v ≤ dist x (γ u) - γ.speed * u := by
  have htri := dist_triangle x (γ u) (γ v)
  have hdist := γ.dist_eq u v hu (hu.trans huv)
  rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at hdist
  linarith

/-- Lower bound `-dist x (γ 0) ≤ dist x (γ u) - γ.speed * u` for `u ≥ 0`. -/
private theorem busemann_lower_bound (γ : GeodesicRay H) (x : H) {u : ℝ} (hu : 0 ≤ u) :
    -dist x (γ 0) ≤ dist x (γ u) - γ.speed * u := by
  have htri := dist_triangle (γ 0) x (γ u)
  have hdist := γ.dist_eq 0 u le_rfl hu
  rw [zero_sub, abs_neg, abs_of_nonneg hu] at hdist
  rw [dist_comm (γ 0) x] at htri
  linarith

/-- The Busemann function `b_γ : H → ℝ` associated with a geodesic ray `γ` (`main.tex:428-430`).
Defined as `0` if `γ.speed = 0`, and `γ.speed * lim_{t → ∞} (d(x, γ(t / γ.speed)) - t)` otherwise
(realized via the infimum of the antitone bounded-below function `u ↦ d(x, γ u) - γ.speed * u`). -/
noncomputable def busemannFn (γ : GeodesicRay H) (x : H) : ℝ :=
  if γ.speed = 0 then 0
  else γ.speed * ⨅ u : {u : ℝ // 0 ≤ u}, (dist x (γ u.1) - γ.speed * u.1)

private theorem busemann_bddBelow (γ : GeodesicRay H) (x : H) :
    BddBelow (Set.range fun u : {u : ℝ // 0 ≤ u} => dist x (γ u.1) - γ.speed * u.1) :=
  ⟨-dist x (γ 0), by rintro _ ⟨u, rfl⟩; exact busemann_lower_bound γ x u.2⟩

/-- Limit characterization: `γ.speed * (d(x, γ u) - γ.speed * u) → busemannFn γ x` as `u → ∞`. -/
theorem tendsto_busemannFn_param (γ : GeodesicRay H) (x : H) :
    Tendsto (fun u : ℝ => γ.speed * (dist x (γ u) - γ.speed * u)) atTop (𝓝 (busemannFn γ x)) := by
  unfold busemannFn
  by_cases hs : γ.speed = 0
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    have hlim : Tendsto (fun u : ℝ => dist x (γ u) - γ.speed * u) atTop
        (𝓝 (⨅ u : {u : ℝ // 0 ≤ u}, (dist x (γ u.1) - γ.speed * u.1))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set L := ⨅ u : {u : ℝ // 0 ≤ u}, (dist x (γ u.1) - γ.speed * u.1)
      have hne : (Set.range fun u : {u : ℝ // 0 ≤ u} => dist x (γ u.1) - γ.speed * u.1).Nonempty :=
        ⟨_, ⟨⟨0, le_rfl⟩, rfl⟩⟩
      obtain ⟨_, ⟨⟨u₀, hu₀⟩, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos hne hε
      refine ⟨u₀, fun u hu => ?_⟩
      have hge : L ≤ dist x (γ u) - γ.speed * u :=
        ciInf_le (busemann_bddBelow γ x) ⟨u, hu₀.trans hu⟩
      have hle : dist x (γ u) - γ.speed * u ≤ dist x (γ u₀) - γ.speed * u₀ :=
        busemann_antitone γ x hu₀ hu
      change dist x (γ u₀) - γ.speed * u₀ < L + ε at hlt
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith
    exact hlim.const_mul γ.speed

/-- Exact paper limit formula (`main.tex:428`): when `γ.speed > 0`,
`γ.speed * (d(x, γ(t / γ.speed)) - t) → busemannFn γ x` as `t → ∞`. -/
theorem tendsto_busemannFn {γ : GeodesicRay H} (hs : 0 < γ.speed) (x : H) :
    Tendsto (fun t : ℝ => γ.speed * (dist x (γ (t / γ.speed)) - t)) atTop (𝓝 (busemannFn γ x)) := by
  have hcomp := (tendsto_busemannFn_param γ x).comp
    (Filter.Tendsto.atTop_div_const hs tendsto_id)
  refine hcomp.congr fun t => ?_
  simp only [Function.comp_apply, id_eq, mul_div_cancel₀ _ hs.ne']

/-- Uniqueness of the Busemann limit: if `γ.speed * (d(x, γ u) - γ.speed * u) → c`, then
`busemannFn γ x = c`. -/
theorem busemannFn_eq_of_tendsto (γ : GeodesicRay H) (x : H) {c : ℝ}
    (hc : Tendsto (fun u : ℝ => γ.speed * (dist x (γ u) - γ.speed * u)) atTop (𝓝 c)) :
    busemannFn γ x = c :=
  tendsto_nhds_unique (tendsto_busemannFn_param γ x) hc

@[simp] theorem busemannFn_const (a x : H) : busemannFn (GeodesicRay.const a) x = 0 := by
  simp [busemannFn]

@[simp] theorem busemannFn_origin (γ : GeodesicRay H) : busemannFn γ (γ 0) = 0 := by
  apply busemannFn_eq_of_tendsto
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [γ.dist_eq 0 u le_rfl hu, zero_sub, abs_neg, abs_of_nonneg hu, sub_self, mul_zero]

/-- Scaling the speed of a geodesic ray by `c ≥ 0` scales its Busemann function by `c`. -/
theorem busemannFn_scale (γ : GeodesicRay H) {c : ℝ} (hc : 0 ≤ c) (x : H) :
    busemannFn (γ.scale hc) x = c * busemannFn γ x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [busemannFn]
  · apply busemannFn_eq_of_tendsto
    have h1 := ((tendsto_busemannFn_param γ x).comp
      (Filter.Tendsto.const_mul_atTop hc_pos tendsto_id)).const_mul c
    refine h1.congr fun u => ?_
    simp only [Function.comp_apply, id_eq, GeodesicRay.scale_apply, GeodesicRay.scale_speed]
    ring

/-- The Busemann function `b_γ` is `γ.speed`-Lipschitz. -/
theorem abs_busemannFn_sub_le (γ : GeodesicRay H) (x y : H) :
    |busemannFn γ x - busemannFn γ y| ≤ γ.speed * dist x y := by
  have hlim : Tendsto (fun u : ℝ =>
      |γ.speed * (dist x (γ u) - γ.speed * u) - γ.speed * (dist y (γ u) - γ.speed * u)|)
      atTop (𝓝 |busemannFn γ x - busemannFn γ y|) :=
    ((tendsto_busemannFn_param γ x).sub (tendsto_busemannFn_param γ y)).abs
  refine le_of_tendsto' hlim fun u => ?_
  have h1 : γ.speed * (dist x (γ u) - γ.speed * u) - γ.speed * (dist y (γ u) - γ.speed * u) =
      γ.speed * (dist x (γ u) - dist y (γ u)) := by ring
  rw [h1, abs_mul, abs_of_nonneg γ.speed_nonneg]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x y (γ u)) γ.speed_nonneg

/-- `|b_γ(x)| ≤ γ.speed * d(x, γ(0))`. -/
theorem abs_busemannFn_le (γ : GeodesicRay H) (x : H) :
    |busemannFn γ x| ≤ γ.speed * dist x (γ 0) := by
  simpa [busemannFn_origin] using abs_busemannFn_sub_le γ x (γ 0)

/-- **Euclidean Busemann formula** (`eqn:Euclidean_view`, `main.tex:432-440`):
in any real inner product space `E`, the Busemann function of `γ(t) = a + t • v` is
`b_γ(x) = -⟪v, x - a⟫`. -/
theorem busemannFn_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a v x : E) :
    busemannFn (GeodesicRay.affine a v) x = -⟪v, x - a⟫_ℝ := by
  by_cases hv : v = 0
  · subst hv
    simp [busemannFn, GeodesicRay.affine]
  · apply busemannFn_eq_of_tendsto
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w := x - a
    -- For `u > 0`, `‖v‖ * (‖w - u • v‖ - ‖v‖ * u) = (‖w‖² / u - 2 ⟪w, v⟫) / (‖w/u - v‖/‖v‖ + 1)`.
    have hnum : Tendsto (fun u : ℝ => ‖w‖ ^ 2 / u - 2 * ⟪v, w⟫_ℝ) atTop (𝓝 (-2 * ⟪v, w⟫_ℝ)) := by
      have h0 : Tendsto (fun u : ℝ => ‖w‖ ^ 2 / u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using h0.sub tendsto_const_nhds
    have hden : Tendsto (fun u : ℝ => ‖u⁻¹ • w - v‖ / ‖v‖ + 1) atTop (𝓝 2) := by
      have hinv : Tendsto (fun u : ℝ => u⁻¹ • w) atTop (𝓝 (0 : E)) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w
      have hsub : Tendsto (fun u : ℝ => ‖u⁻¹ • w - v‖) atTop (𝓝 ‖(0 : E) - v‖) :=
        (hinv.sub tendsto_const_nhds).norm
      simp only [zero_sub, norm_neg] at hsub
      have hdiv : Tendsto (fun u : ℝ => ‖u⁻¹ • w - v‖ / ‖v‖) atTop (𝓝 1) := by
        simpa [div_self hvpos.ne'] using hsub.div_const ‖v‖
      simpa [one_add_one_eq_two] using hdiv.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hquot : Tendsto (fun u : ℝ => (‖w‖ ^ 2 / u - 2 * ⟪v, w⟫_ℝ) / (‖u⁻¹ • w - v‖ / ‖v‖ + 1))
        atTop (𝓝 (-⟪v, w⟫_ℝ)) := by
      have h := hnum.div hden two_ne_zero
      convert h using 2
      ring
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    simp only [GeodesicRay.affine, dist_eq_norm]
    have hsub_eq : x - (a + u • v) = w - u • v := by simp only [w]; abel
    rw [hsub_eq]
    have hdenom_pos : 0 < ‖w - u • v‖ + ‖v‖ * u := by positivity
    have hnorm_u : ‖u⁻¹ • w - v‖ = ‖w - u • v‖ / u := by
      have h1 : u⁻¹ • (w - u • v) = u⁻¹ • w - v := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hu.ne', one_smul]
      rw [← h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_eq_div]
    have hsq : ‖w - u • v‖ ^ 2 - (‖v‖ * u) ^ 2 = ‖w‖ ^ 2 - 2 * u * ⟪v, w⟫_ℝ := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hu, inner_smul_right,
        real_inner_comm w v]
      ring
    have hdiff : ‖w - u • v‖ - ‖v‖ * u =
        (‖w‖ ^ 2 - 2 * u * ⟪v, w⟫_ℝ) / (‖w - u • v‖ + ‖v‖ * u) := by
      rw [eq_div_iff hdenom_pos.ne']
      linarith [hsq]
    rw [hdiff, hnorm_u]
    have hden2 : ‖w - u • v‖ / u / ‖v‖ + 1 ≠ 0 := by positivity
    field_simp [hu.ne', hvpos.ne', hdenom_pos.ne']

end Busemann

/-! ### Fundamental Busemann–CAT(0) inequality and geodesic convexity -/

section HadamardCore

variable {H : Type*} [MetricSpace H] [Cslib.CompleteCAT0Space H]

/-- **Fundamental Busemann–CAT(0) inequality**: for any geodesic ray `γ` in a Hadamard space,
any point `y`, and any `t ≥ 0`,
`d(y, γ(t))² ≤ d(y, γ(0))² + 2 t b_γ(y) + s_γ² t²`. -/
theorem dist_ray_sq_le (γ : GeodesicRay H) (y : H) {t : ℝ} (ht : 0 ≤ t) :
    dist y (γ t) ^ 2 ≤ dist y (γ 0) ^ 2 + 2 * t * busemannFn γ y + γ.speed ^ 2 * t ^ 2 := by
  by_cases hs : γ.speed = 0
  · rw [γ.apply_eq_zero_of_speed_eq_zero hs ht]
    simp [busemannFn, hs]
  · have hs_pos : 0 < γ.speed := lt_of_le_of_ne γ.speed_nonneg (Ne.symm hs)
    -- Apply `Cslib.CAT0.isPointAt_of_dist` on `[0, T]` with `λ = t / T` and let `T → ∞`.
    have hbound : ∀ᶠ T : ℝ in atTop,
        dist y (γ t) ^ 2 ≤
          dist y (γ 0) ^ 2 - (t / T) * dist y (γ 0) ^ 2 +
          t * ((dist y (γ T) - γ.speed * T) * ((dist y (γ T) + γ.speed * T) / T)) +
          γ.speed ^ 2 * t ^ 2 := by
      filter_upwards [eventually_gt_atTop (max t 0)] with T hT
      have hT_pos : 0 < T := lt_of_le_of_lt (le_max_right t 0) hT
      have ht_lt : t < T := lt_of_le_of_lt (le_max_left t 0) hT
      set lam := t / T
      have hlam0 : 0 ≤ lam := div_nonneg ht hT_pos.le
      have hlam1 : lam ≤ 1 := (div_le_one hT_pos).mpr ht_lt.le
      have hd0T : dist (γ 0) (γ T) = γ.speed * T := by
        rw [γ.dist_eq 0 T le_rfl hT_pos.le, zero_sub, abs_neg, abs_of_pos hT_pos]
      have hd0t : dist (γ 0) (γ t) = lam * dist (γ 0) (γ T) := by
        rw [γ.dist_eq 0 t le_rfl ht, zero_sub, abs_neg, abs_of_nonneg ht, hd0T]
        simp only [lam]; field_simp [hT_pos.ne']
      have hdtT : dist (γ t) (γ T) = (1 - lam) * dist (γ 0) (γ T) := by
        rw [γ.dist_eq t T ht hT_pos.le, abs_of_neg (sub_neg.mpr ht_lt), neg_sub, hd0T]
        simp only [lam]; field_simp [hT_pos.ne']
      have hpt := Cslib.CAT0.isPointAt_of_dist hlam0 hlam1 hd0t hdtT y
      rw [hd0T] at hpt
      have halg : (1 - lam) * dist y (γ 0) ^ 2 + lam * dist y (γ T) ^ 2 -
          lam * (1 - lam) * (γ.speed * T) ^ 2 =
          dist y (γ 0) ^ 2 - (t / T) * dist y (γ 0) ^ 2 +
          t * ((dist y (γ T) - γ.speed * T) * ((dist y (γ T) + γ.speed * T) / T)) +
          γ.speed ^ 2 * t ^ 2 := by
        simp only [lam]
        field_simp [hT_pos.ne']
        ring
      linarith
    -- Compute the limit of the RHS as `T → ∞`.
    have h1 : Tendsto (fun T : ℝ => (t / T) * dist y (γ 0) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ => t / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      simpa using h0.mul_const (dist y (γ 0) ^ 2)
    have h2 : Tendsto (fun T : ℝ => dist y (γ T) - γ.speed * T) atTop
        (𝓝 (busemannFn γ y / γ.speed)) := by
      have h := (tendsto_busemannFn_param γ y).div_const γ.speed
      refine h.congr fun T => ?_
      rw [mul_div_cancel_left₀ _ hs_pos.ne']
    have h3 : Tendsto (fun T : ℝ => (dist y (γ T) + γ.speed * T) / T) atTop (𝓝 (2 * γ.speed)) := by
      have h0 : Tendsto (fun T : ℝ => (dist y (γ T) - γ.speed * T) / T) atTop (𝓝 0) :=
        h2.div_atTop tendsto_id
      have hsum : Tendsto (fun T : ℝ => (dist y (γ T) - γ.speed * T) / T + 2 * γ.speed)
          atTop (𝓝 (2 * γ.speed)) := by simpa using h0.add tendsto_const_nhds
      refine hsum.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      field_simp [hT.ne']
      ring
    have hprod : Tendsto
        (fun T : ℝ => t * ((dist y (γ T) - γ.speed * T) * ((dist y (γ T) + γ.speed * T) / T)))
        atTop (𝓝 (2 * t * busemannFn γ y)) := by
      have h := (h2.mul h3).const_mul t
      convert h using 2
      field_simp [hs_pos.ne']
    have hrhs : Tendsto (fun T : ℝ =>
        dist y (γ 0) ^ 2 - (t / T) * dist y (γ 0) ^ 2 +
        t * ((dist y (γ T) - γ.speed * T) * ((dist y (γ T) + γ.speed * T) / T)) +
        γ.speed ^ 2 * t ^ 2)
        atTop (𝓝 (dist y (γ 0) ^ 2 + 2 * t * busemannFn γ y + γ.speed ^ 2 * t ^ 2)) := by
      have h := (((tendsto_const_nhds (x := dist y (γ 0) ^ 2)).sub h1).add hprod).add
        (tendsto_const_nhds (x := γ.speed ^ 2 * t ^ 2))
      simpa only [sub_zero] using h
    exact ge_of_tendsto hrhs hbound

/-- A subset `K ⊆ H` is geodesically convex if it contains every geodesic segment between any
two of its points (`main.tex:409-410`). -/
@[expose]
def IsGeodesicallyConvex (K : Set H) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ b : H, Cslib.CAT0.IsPointAt x y t b → b ∈ K

private theorem IsGeodesicallyConvex.mid_mem {K : Set H} (hconv : IsGeodesicallyConvex K) :
    ∀ x ∈ K, ∀ v ∈ K, ∀ m : H, dist x m = dist x v / 2 → dist m v = dist x v / 2 → m ∈ K :=
  fun x hx v hv m h1 h2 => hconv x hx v hv (1 / 2) (by norm_num) (by norm_num) m
    (Cslib.CAT0.isPointAt_of_dist (by norm_num) (by norm_num) (by linarith) (by linarith))

/-- Nearest-point projection `proj_K : H → K` onto a nonempty closed geodesically convex set `K`
(`main.tex:411-416`), constructed via `Cslib.CAT0.exists_proj`. -/
noncomputable def projConvex {K : Set H} (hK : IsClosed K) (hne : K.Nonempty)
    (hconv : IsGeodesicallyConvex K) (y : H) : H :=
  (Cslib.CAT0.exists_proj K hK hne hconv.mid_mem y).choose

theorem projConvex_mem {K : Set H} (hK : IsClosed K) (hne : K.Nonempty)
    (hconv : IsGeodesicallyConvex K) (y : H) : projConvex hK hne hconv y ∈ K :=
  (Cslib.CAT0.exists_proj K hK hne hconv.mid_mem y).choose_spec.1

theorem dist_projConvex_le {K : Set H} (hK : IsClosed K) (hne : K.Nonempty)
    (hconv : IsGeodesicallyConvex K) (y : H) {q : H} (hq : q ∈ K) :
    dist y (projConvex hK hne hconv y) ≤ dist y q :=
  (Cslib.CAT0.exists_proj K hK hne hconv.mid_mem y).choose_spec.2.1 q hq

theorem dist_projConvex_sq_add_le {K : Set H} (hK : IsClosed K) (hne : K.Nonempty)
    (hconv : IsGeodesicallyConvex K) (y : H) {q : H} (hq : q ∈ K) :
    dist y (projConvex hK hne hconv y) ^ 2 + dist (projConvex hK hne hconv y) q ^ 2 ≤
      dist y q ^ 2 :=
  (Cslib.CAT0.exists_proj K hK hne hconv.mid_mem y).choose_spec.2.2 q hq

theorem dist_projConvex_to_mem_le {K : Set H} (hK : IsClosed K) (hne : K.Nonempty)
    (hconv : IsGeodesicallyConvex K) (y : H) {q : H} (hq : q ∈ K) :
    dist (projConvex hK hne hconv y) q ≤ dist y q := by
  have h := dist_projConvex_sq_add_le hK hne hconv y hq
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp
    (by linarith [sq_nonneg (dist y (projConvex hK hne hconv y))])

/-- Uniqueness of the nearest-point projection onto a closed geodesically convex set `K`. -/
theorem eq_projConvex_of_dist_le {K : Set H} (hK : IsClosed K) (hne : K.Nonempty)
    (hconv : IsGeodesicallyConvex K) {y p : H} (hp : p ∈ K) (hmin : ∀ q ∈ K, dist y p ≤ dist y q) :
    p = projConvex hK hne hconv y := by
  have h1 := dist_projConvex_sq_add_le hK hne hconv y hp
  have h2 := hmin (projConvex hK hne hconv y) (projConvex_mem hK hne hconv y)
  have h2sq : dist y p ^ 2 ≤ dist y (projConvex hK hne hconv y) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h2 2
  have hzero : dist (projConvex hK hne hconv y) p = 0 :=
    (sq_nonpos_iff _).mp (by linarith)
  exact (dist_eq_zero.mp hzero).symm

end HadamardCore

/-! ### Horospherically convex optimization and Theorem 2.4 (Section 2.3) -/

section HorosphericalOpt

variable {H : Type*} [MetricSpace H]

/-- `γ` is a Busemann subgradient of `f` at `x ∈ K` (`eqn:Busemann_subgradient`,
`main.tex:447-451`): `γ(0) = x` and `f(y) ≥ f(x) + b_γ(y)` for all `y ∈ K`. -/
@[expose]
def IsBusemannSubgradient (K : Set H) (f : H → ℝ) (x : H) (γ : GeodesicRay H) : Prop :=
  γ 0 = x ∧ ∀ y ∈ K, f x + busemannFn γ y ≤ f y

/-- `f : H → ℝ` is horospherically convex (Busemann subdifferentiable) on `K` if it admits a
Busemann subgradient at every point of `K` (`main.tex:456-458`). -/
@[expose]
def IsHorosphericallyConvex (K : Set H) (f : H → ℝ) : Prop :=
  ∀ x ∈ K, ∃ γ : GeodesicRay H, IsBusemannSubgradient K f x γ

/-- A Busemann subgradient of speed `≤ L` at `x` certifies `f x - f y ≤ L * dist x y`. -/
theorem sub_le_of_isBusemannSubgradient {K : Set H} {f : H → ℝ} {x y : H} {γ : GeodesicRay H}
    {L : ℝ} (hsub : IsBusemannSubgradient K f x γ) (hy : y ∈ K) (hL : γ.speed ≤ L) :
    f x - f y ≤ L * dist x y := by
  have h1 := hsub.2 y hy
  have h2 := abs_busemannFn_le γ y
  rw [hsub.1, dist_comm y x] at h2
  have h3 := (abs_le.mp h2).1
  have h4 : γ.speed * dist x y ≤ L * dist x y := mul_le_mul_of_nonneg_right hL dist_nonneg
  linarith

variable [Cslib.CompleteCAT0Space H]

/-- One outer iteration of the incremental Busemann subgradient method (`main.tex:480-489`):
applies projected steps along subgradients of `f_0, f_1, …, f_m` with step size `t`. -/
noncomputable def incrementalSubgradientStep {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : Fin (m + 1) → H → GeodesicRay H) (t : ℝ) (x : H) : H :=
  (List.finRange (m + 1)).foldl
    (fun z k => projConvex hK hne hconv (subgrad k z t)) x

theorem incrementalSubgradientStep_eq_foldl {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : Fin (m + 1) → H → GeodesicRay H) (t : ℝ) (x : H) :
    incrementalSubgradientStep hK hne hconv subgrad t x =
      (List.finRange (m + 1)).foldl
        (fun z k => projConvex hK hne hconv (subgrad k z t)) x := by rfl

/-- Iteration-indexed variant of the incremental Busemann subgradient sequence, allowing
the chosen subgradient at outer iteration `i` and inner step `k` to depend on `i`. -/
noncomputable def incrementalSubgradientSeqIndexed {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : ℕ → Fin (m + 1) → H → GeodesicRay H) (stepSize : ℕ → ℝ) (x0 : H) : ℕ → H
  | 0 => x0
  | i + 1 => incrementalSubgradientStep hK hne hconv (subgrad i) (stepSize i)
      (incrementalSubgradientSeqIndexed hK hne hconv subgrad stepSize x0 i)

@[simp]
theorem incrementalSubgradientSeqIndexed_zero {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : ℕ → Fin (m + 1) → H → GeodesicRay H) (stepSize : ℕ → ℝ) (x0 : H) :
    incrementalSubgradientSeqIndexed hK hne hconv subgrad stepSize x0 0 = x0 := by rfl

theorem incrementalSubgradientSeqIndexed_succ {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : ℕ → Fin (m + 1) → H → GeodesicRay H) (stepSize : ℕ → ℝ) (x0 : H) (i : ℕ) :
    incrementalSubgradientSeqIndexed hK hne hconv subgrad stepSize x0 (i + 1) =
      incrementalSubgradientStep hK hne hconv (subgrad i) (stepSize i)
        (incrementalSubgradientSeqIndexed hK hne hconv subgrad stepSize x0 i) := by rfl

/-- The iterate sequence `x^0, x^1, …` of the incremental Busemann subgradient method
(`main.tex:480-489`). -/
noncomputable def incrementalSubgradientSeq {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : Fin (m + 1) → H → GeodesicRay H) (stepSize : ℕ → ℝ) (x0 : H) : ℕ → H :=
  incrementalSubgradientSeqIndexed hK hne hconv (fun _ => subgrad) stepSize x0

theorem incrementalSubgradientStep_mem {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : Fin (m + 1) → H → GeodesicRay H) (t : ℝ) {x : H} (hx : x ∈ K) :
    incrementalSubgradientStep hK hne hconv subgrad t x ∈ K := by
  unfold incrementalSubgradientStep
  suffices ∀ (xs : List (Fin (m + 1))) (z : H), z ∈ K →
      xs.foldl (fun w k => projConvex hK hne hconv (subgrad k w t)) z ∈ K from
    this _ x hx
  intro xs
  induction xs with
  | nil => intro z hz; exact hz
  | cons k xs ih =>
    intro z _
    exact ih _ (projConvex_mem hK hne hconv _)

theorem incrementalSubgradientSeqIndexed_mem {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : ℕ → Fin (m + 1) → H → GeodesicRay H) (stepSize : ℕ → ℝ) {x0 : H} (hx0 : x0 ∈ K)
    (i : ℕ) :
    incrementalSubgradientSeqIndexed hK hne hconv subgrad stepSize x0 i ∈ K := by
  induction i with
  | zero => exact hx0
  | succ i ih => exact incrementalSubgradientStep_mem hK hne hconv (subgrad i) _ ih

theorem incrementalSubgradientSeq_mem {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    (subgrad : Fin (m + 1) → H → GeodesicRay H) (stepSize : ℕ → ℝ) {x0 : H} (hx0 : x0 ∈ K)
    (i : ℕ) :
    incrementalSubgradientSeq hK hne hconv subgrad stepSize x0 i ∈ K :=
  incrementalSubgradientSeqIndexed_mem hK hne hconv (fun _ => subgrad) stepSize hx0 i

/-- Key one-outer-iteration descent inequality for Algorithm 2:
`d(x^{i+1}, x*)² ≤ d(x^i, x*)² - 2 t (f(x^i) - f(x*)) + L² (m + 1)² t²`. -/
private theorem incrementalSubgradientStep_descent {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    {f : Fin (m + 1) → H → ℝ} {subgrad : Fin (m + 1) → H → GeodesicRay H} {L : ℝ}
    (hL0 : 0 ≤ L)
    (hsub : ∀ k, ∀ z ∈ K, IsBusemannSubgradient K (f k) z (subgrad k z))
    (hspd : ∀ k, ∀ z ∈ K, (subgrad k z).speed ≤ L)
    {t : ℝ} (ht : 0 ≤ t) {x xStar : H} (hx : x ∈ K) (hxStar : xStar ∈ K) :
    dist (incrementalSubgradientStep hK hne hconv subgrad t x) xStar ^ 2 ≤
      dist x xStar ^ 2 -
        2 * t * ((∑ k : Fin (m + 1), f k x) - (∑ k : Fin (m + 1), f k xStar)) +
        L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 := by
  -- Prove by induction on prefixes of `List.finRange (m + 1)` of length `r`.
  have hprefix : ∀ (r : ℕ) (hr : r ≤ m + 1),
      let z := ((List.finRange (m + 1)).take r).foldl
        (fun w k => projConvex hK hne hconv (subgrad k w t)) x
      z ∈ K ∧
      dist z x ≤ (r : ℝ) * L * t ∧
      dist z xStar ^ 2 ≤
        dist x xStar ^ 2 -
          2 * t * (((List.finRange (m + 1)).take r).map (fun k => f k x - f k xStar)).sum +
          (r : ℝ) ^ 2 * L ^ 2 * t ^ 2 := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [hx]
    | succ r ih =>
      intro hr
      have hr_lt : r < m + 1 := Nat.lt_of_succ_le hr
      have htake : (List.finRange (m + 1)).take (r + 1) =
          (List.finRange (m + 1)).take r ++ [⟨r, hr_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hr_lt])]
        simp
      obtain ⟨hzK, hz_drift, hz_desc⟩ := ih (Nat.le_of_succ_le hr)
      set z := ((List.finRange (m + 1)).take r).foldl
        (fun w k => projConvex hK hne hconv (subgrad k w t)) x
      set k : Fin (m + 1) := ⟨r, hr_lt⟩
      set γ := subgrad k z
      set z' := projConvex hK hne hconv (γ t)
      have hz'_eq : ((List.finRange (m + 1)).take (r + 1)).foldl
          (fun w k => projConvex hK hne hconv (subgrad k w t)) x = z' := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hz'_eq]
      have hz'K : z' ∈ K := projConvex_mem hK hne hconv (γ t)
      have hγ_sub := hsub k z hzK
      have hγ_spd := hspd k z hzK
      -- Drift bound: `dist z' z ≤ dist (γ t) z = γ.speed * t ≤ L * t`.
      have hstep_drift : dist z' z ≤ L * t := by
        calc dist z' z ≤ dist (γ t) z := dist_projConvex_to_mem_le hK hne hconv (γ t) hzK
          _ = γ.speed * t := by
              rw [← hγ_sub.1, γ.dist_eq t 0 ht le_rfl, sub_zero, abs_of_nonneg ht]
          _ ≤ L * t := mul_le_mul_of_nonneg_right hγ_spd ht
      have hz'_drift : dist z' x ≤ ((r + 1 : ℕ) : ℝ) * L * t := by
        calc dist z' x ≤ dist z' z + dist z x := dist_triangle z' z x
          _ ≤ L * t + (r : ℝ) * L * t := add_le_add hstep_drift hz_drift
          _ = ((r + 1 : ℕ) : ℝ) * L * t := by push_cast; ring
      -- Single-step descent bound at `z`:
      have hproj_xStar : dist z' xStar ^ 2 ≤ dist (γ t) xStar ^ 2 :=
        pow_le_pow_left₀ dist_nonneg (dist_projConvex_to_mem_le hK hne hconv (γ t) hxStar) 2
      have hcat0 := dist_ray_sq_le γ xStar ht
      rw [hγ_sub.1, dist_comm xStar z, dist_comm xStar (γ t)] at hcat0
      have hbus_le : busemannFn γ xStar ≤ f k xStar - f k z := by linarith [hγ_sub.2 xStar hxStar]
      -- Lipschitz comparison `f k x - f k z ≤ L * dist x z ≤ r * L² * t`.
      have hlip : f k x - f k z ≤ (r : ℝ) * L ^ 2 * t := by
        have h1 := sub_le_of_isBusemannSubgradient (hsub k x hx) hzK (hspd k x hx)
        rw [dist_comm x z] at h1
        calc f k x - f k z ≤ L * dist z x := h1
          _ ≤ L * ((r : ℝ) * L * t) := mul_le_mul_of_nonneg_left hz_drift hL0
          _ = (r : ℝ) * L ^ 2 * t := by ring
      have hspd_sq : γ.speed ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ γ.speed_nonneg hγ_spd 2
      have hsum_eq : (((List.finRange (m + 1)).take (r + 1)).map
          (fun j => f j x - f j xStar)).sum =
          (((List.finRange (m + 1)).take r).map (fun j => f j x - f j xStar)).sum +
          (f k x - f k xStar) := by
        rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      refine ⟨hz'K, hz'_drift, ?_⟩
      rw [hsum_eq]
      have h1 : dist z' xStar ^ 2 ≤
          dist z xStar ^ 2 - 2 * t * (f k z - f k xStar) + L ^ 2 * t ^ 2 := by
        nlinarith [sq_nonneg t]
      have h2 : 2 * t * (f k x - f k z) ≤ 2 * (r : ℝ) * L ^ 2 * t ^ 2 := by
        have := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 2 * t)
        linarith
      have hsq_id : ((r + 1 : ℕ) : ℝ) ^ 2 * L ^ 2 * t ^ 2 =
          (r : ℝ) ^ 2 * L ^ 2 * t ^ 2 + 2 * (r : ℝ) * L ^ 2 * t ^ 2 + L ^ 2 * t ^ 2 := by
        push_cast; ring
      linarith
  have hfull := (hprefix (m + 1) le_rfl).2.2
  rw [show (List.finRange (m + 1)).take (m + 1) = List.finRange (m + 1) by simp] at hfull
  have hsum_fin : ((List.finRange (m + 1)).map (fun k => f k x - f k xStar)).sum =
      (∑ k : Fin (m + 1), f k x) - (∑ k : Fin (m + 1), f k xStar) := by
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_def]
  rw [hsum_fin] at hfull
  unfold incrementalSubgradientStep
  linarith

/-! #### Elementary harmonic and square-root tail bounds for Theorem 2.4 -/

private theorem harmonic_tail_le_log_three {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc ((N + 1) / 2) N, (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log 3 := by
  set M := (N + 1) / 2
  have hM_pos : 1 ≤ M := by omega
  have hMN : M ≤ N := by omega
  -- Bound each `1 / (j + 1) ≤ log (j + 1) - log j = log ((j + 1) / j)` using `1 - 1/x ≤ log x`.
  have hterm : ∀ j : ℕ, 1 ≤ j →
      (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hj1_pos hj_pos)
    rw [Real.log_div hj1_pos.ne' hj_pos.ne', inv_div] at hlog
    have hEq : 1 - (j : ℝ) / ((j : ℝ) + 1) = 1 / ((j : ℝ) + 1) := by field_simp; ring
    linarith
  have hsum_le : ∑ j ∈ Finset.Icc M N, (1 : ℝ) / ((j : ℝ) + 1) ≤
      ∑ j ∈ Finset.Icc M N, (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) :=
    Finset.sum_le_sum fun j hj => hterm j (hM_pos.trans (Finset.mem_Icc.mp hj).1)
  -- Telescope `∑_{j=M}^N (log(j+1) - log j) = log(N+1) - log M`.
  have htelesc : ∀ a b : ℕ, a ≤ b →
      ∑ j ∈ Finset.Icc a b, (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) =
        Real.log ((b : ℝ) + 1) - Real.log (a : ℝ) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast; ring
  rw [htelesc M N hMN] at hsum_le
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hN1_real : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [← Real.log_div hN1_real.ne' hM_real.ne'] at hsum_le
  refine hsum_le.trans (Real.log_le_log (div_pos hN1_real hM_real) ?_)
  rw [div_le_iff₀ hM_real]
  have h3M : N + 1 ≤ 3 * M := by omega
  exact_mod_cast h3M

private theorem inv_sqrt_tail_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt ((N : ℝ) + 2) / 4 ≤
      ∑ j ∈ Finset.Icc ((N + 1) / 2) N, (1 : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
  set M := (N + 1) / 2
  have hcard : (Finset.Icc M N).card = N + 1 - M := by simp [Nat.card_Icc]
  have hterm : ∀ j ∈ Finset.Icc M N,
      (1 : ℝ) / Real.sqrt ((N : ℝ) + 1) ≤ 1 / Real.sqrt ((j : ℝ) + 1) := by
    intro j hj
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hjN 1)
  have hsum_ge : ((N + 1 - M : ℕ) : ℝ) / Real.sqrt ((N : ℝ) + 1) ≤
      ∑ j ∈ Finset.Icc M N, (1 : ℝ) / Real.sqrt ((j : ℝ) + 1) := by
    have h := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div] at h
    exact h
  refine le_trans ?_ hsum_ge
  have hsq_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hsq_pos]
  -- Need `sqrt(N + 2) * sqrt(N + 1) ≤ 4 * (N + 1 - M)`.
  have hc_nat : N + 1 ≤ 2 * (N + 1 - M) := by omega
  have hc_real : (N : ℝ) + 1 ≤ 2 * ((N + 1 - M : ℕ) : ℝ) := by exact_mod_cast hc_nat
  have hsq_le : Real.sqrt ((N : ℝ) + 2) * Real.sqrt ((N : ℝ) + 1) ≤ 2 * ((N : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  linarith

/-- Iteration-indexed version of **Theorem 2.4** (`thm:incremental_subgradient`,
`main.tex:493-512`), permitting the subgradient ray choice to depend on the outer iteration `i`
(as occurs when concrete basis representatives vary across iterations). -/
theorem theorem_incremental_subgradient_indexed {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    {f : Fin (m + 1) → H → ℝ} {subgrad : ℕ → Fin (m + 1) → H → GeodesicRay H}
    {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hsub : ∀ i k, ∀ z ∈ K, IsBusemannSubgradient K (f k) z (subgrad i k z))
    (hspd : ∀ i k, ∀ z ∈ K, (subgrad i k z).speed ≤ L)
    {x0 xStar : H} (hx0 : x0 ∈ K) (hxStar : xStar ∈ K)
    {stepSize : ℕ → ℝ}
    (hstep_lo : ∀ i : ℕ, D / (2 * L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)) ≤ stepSize i)
    (hstep_hi : ∀ i : ℕ, stepSize i ≤ D / (L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)))
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ i ∈ Finset.Icc 1 N,
      (∑ k : Fin (m + 1),
        f k (incrementalSubgradientSeqIndexed hK hne hconv subgrad stepSize x0 i)) -
        (∑ k : Fin (m + 1), f k xStar) ≤
        4 * (1 + Real.log 3) * ((m + 1 : ℕ) : ℝ) * L * D / Real.sqrt ((N : ℝ) + 2) := by
  set x := incrementalSubgradientSeqIndexed hK hne hconv subgrad stepSize x0
  set F : H → ℝ := fun z => ∑ k : Fin (m + 1), f k z
  set M := (N + 1) / 2
  have hM1 : 1 ≤ M := by omega
  have hMN : M ≤ N := by omega
  have hIcc_ne : (Finset.Icc M N).Nonempty := ⟨M, Finset.mem_Icc.mpr ⟨le_rfl, hMN⟩⟩
  obtain ⟨iStar, hiStar_mem, hiStar_min⟩ :=
    (Finset.Icc M N).exists_min_image (fun j => F (x j)) hIcc_ne
  refine ⟨iStar, Finset.mem_Icc.mpr ⟨hM1.trans (Finset.mem_Icc.mp hiStar_mem).1,
    (Finset.mem_Icc.mp hiStar_mem).2⟩, ?_⟩
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have ht_pos : ∀ j : ℕ, 0 < stepSize j := fun j =>
    lt_of_lt_of_le (by positivity) (hstep_lo j)
  -- Sum the one-step descent inequality over `j ∈ Icc M N`.
  have hone : ∀ j : ℕ,
      2 * stepSize j * (F (x j) - F xStar) ≤
        (dist (x j) xStar ^ 2 - dist (x (j + 1)) xStar ^ 2) +
        L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * stepSize j ^ 2 := by
    intro j
    have hd := incrementalSubgradientStep_descent hK hne hconv hL.le (hsub j) (hspd j)
      (ht_pos j).le
      (incrementalSubgradientSeqIndexed_mem hK hne hconv subgrad stepSize hx0 j) hxStar
    change dist (x (j + 1)) xStar ^ 2 ≤
      dist (x j) xStar ^ 2 - 2 * stepSize j * (F (x j) - F xStar) +
      L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * stepSize j ^ 2 at hd
    linarith
  have hsum_desc : ∑ j ∈ Finset.Icc M N, 2 * stepSize j * (F (x j) - F xStar) ≤
      (∑ j ∈ Finset.Icc M N, (dist (x j) xStar ^ 2 - dist (x (j + 1)) xStar ^ 2)) +
      ∑ j ∈ Finset.Icc M N, L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * stepSize j ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hone j
  -- Telescope the squared-distance differences.
  have htelesc : ∀ a b : ℕ, a ≤ b →
      ∑ j ∈ Finset.Icc a b, (dist (x j) xStar ^ 2 - dist (x (j + 1)) xStar ^ 2) =
        dist (x a) xStar ^ 2 - dist (x (b + 1)) xStar ^ 2 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  rw [htelesc M N hMN] at hsum_desc
  have hdistM : dist (x M) xStar ^ 2 - dist (x (N + 1)) xStar ^ 2 ≤ D ^ 2 := by
    have h1 := hdiam (x M)
      (incrementalSubgradientSeqIndexed_mem hK hne hconv subgrad stepSize hx0 M) xStar hxStar
    have h1sq : dist (x M) xStar ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    linarith [sq_nonneg (dist (x (N + 1)) xStar)]
  -- Lower bound the LHS by `(2 * ∑ t_j) * (F(x_{i*}) - F(x*))`.
  have hlhs_ge : (2 * ∑ j ∈ Finset.Icc M N, stepSize j) * (F (x iStar) - F xStar) ≤
      ∑ j ∈ Finset.Icc M N, 2 * stepSize j * (F (x j) - F xStar) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hle := hiStar_min j hj
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [ht_pos j])
  -- Upper bound `∑ L² (m + 1)² t_j² ≤ D² * ∑ 1 / (j + 1) ≤ D² * log 3`.
  have hnum_sq : ∑ j ∈ Finset.Icc M N, L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * stepSize j ^ 2 ≤
      D ^ 2 * Real.log 3 := by
    calc ∑ j ∈ Finset.Icc M N, L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 * stepSize j ^ 2
        ≤ ∑ j ∈ Finset.Icc M N, D ^ 2 * ((1 : ℝ) / ((j : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have htsq : stepSize j ^ 2 ≤
              (D / (L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1))) ^ 2 :=
            pow_le_pow_left₀ (ht_pos j).le (hstep_hi j) 2
          have hcalc : L ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 *
              (D / (L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1))) ^ 2 =
              D ^ 2 * (1 / ((j : ℝ) + 1)) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hj_pos.le]
            field_simp [hL.ne', hm1_pos.ne', hj_pos.ne']
          rw [← hcalc]
          exact mul_le_mul_of_nonneg_left htsq (by positivity)
      _ = D ^ 2 * ∑ j ∈ Finset.Icc M N, (1 : ℝ) / ((j : ℝ) + 1) := by rw [Finset.mul_sum]
      _ ≤ D ^ 2 * Real.log 3 :=
          mul_le_mul_of_nonneg_left (harmonic_tail_le_log_three hN) (by positivity)
  -- Lower bound `2 * ∑ t_j ≥ (D / (L (m + 1))) * (√(N + 2) / 4)`.
  have hden_ge : D / (L * ((m + 1 : ℕ) : ℝ)) * (Real.sqrt ((N : ℝ) + 2) / 4) ≤
      2 * ∑ j ∈ Finset.Icc M N, stepSize j := by
    calc D / (L * ((m + 1 : ℕ) : ℝ)) * (Real.sqrt ((N : ℝ) + 2) / 4)
        ≤ D / (L * ((m + 1 : ℕ) : ℝ)) *
            ∑ j ∈ Finset.Icc M N, (1 : ℝ) / Real.sqrt ((j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (inv_sqrt_tail_ge hN) (by positivity)
      _ = ∑ j ∈ Finset.Icc M N,
            2 * (D / (2 * L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((j : ℝ) + 1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj_pos : (0 : ℝ) < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          field_simp [hL.ne', hm1_pos.ne', hj_pos.ne']
      _ ≤ ∑ j ∈ Finset.Icc M N, 2 * stepSize j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep_lo j) (by norm_num)
      _ = 2 * ∑ j ∈ Finset.Icc M N, stepSize j := by rw [Finset.mul_sum]
  have hden_pos : 0 < 2 * ∑ j ∈ Finset.Icc M N, stepSize j :=
    lt_of_lt_of_le (by positivity) hden_ge
  have hnum_tot : (2 * ∑ j ∈ Finset.Icc M N, stepSize j) * (F (x iStar) - F xStar) ≤
      D ^ 2 * (1 + Real.log 3) := by
    linarith
  have hdiv : F (x iStar) - F xStar ≤
      (D ^ 2 * (1 + Real.log 3)) / (2 * ∑ j ∈ Finset.Icc M N, stepSize j) :=
    (le_div_iff₀' hden_pos).mpr hnum_tot
  have h1log : 0 ≤ 1 + Real.log 3 := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  refine hdiv.trans ?_
  calc (D ^ 2 * (1 + Real.log 3)) / (2 * ∑ j ∈ Finset.Icc M N, stepSize j)
      ≤ (D ^ 2 * (1 + Real.log 3)) /
          (D / (L * ((m + 1 : ℕ) : ℝ)) * (Real.sqrt ((N : ℝ) + 2) / 4)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 4 * (1 + Real.log 3) * ((m + 1 : ℕ) : ℝ) * L * D / Real.sqrt ((N : ℝ) + 2) := by
        have hsqN : Real.sqrt ((N : ℝ) + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hD.ne', hL.ne', hm1_pos.ne', hsqN]

/-- **Theorem 2.4** (`thm:incremental_subgradient`, `main.tex:493-512`, Goodwin–Lewis–Genaro–Nicolae
2026, Theorem 6.4):
if `K ⊆ H` is nonempty, closed, and geodesically convex with pairwise distances bounded by `D > 0`,
each `f_k` (`k = 0, …, m`) has Busemann subgradient `subgrad k` of speed `≤ L` (`L > 0`),
`x* ∈ K` minimizes `f = ∑_{k=0}^m f_k`, and the step sizes satisfy
`D / (2 L (m + 1) √(i + 1)) ≤ t_i ≤ D / (L (m + 1) √(i + 1))`,
then for every `N ≥ 1`, there exists `i ∈ {1, …, N}` with
`f(x^i) - f(x*) ≤ 4 (1 + log 3) (m + 1) L D / √(N + 2)`. -/
theorem theorem_incremental_subgradient {m : ℕ} {K : Set H}
    (hK : IsClosed K) (hne : K.Nonempty) (hconv : IsGeodesicallyConvex K)
    {f : Fin (m + 1) → H → ℝ} {subgrad : Fin (m + 1) → H → GeodesicRay H}
    {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hsub : ∀ k, ∀ z ∈ K, IsBusemannSubgradient K (f k) z (subgrad k z))
    (hspd : ∀ k, ∀ z ∈ K, (subgrad k z).speed ≤ L)
    {x0 xStar : H} (hx0 : x0 ∈ K) (hxStar : xStar ∈ K)
    {stepSize : ℕ → ℝ}
    (hstep_lo : ∀ i : ℕ, D / (2 * L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)) ≤ stepSize i)
    (hstep_hi : ∀ i : ℕ, stepSize i ≤ D / (L * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((i : ℝ) + 1)))
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ i ∈ Finset.Icc 1 N,
      (∑ k : Fin (m + 1), f k (incrementalSubgradientSeq hK hne hconv subgrad stepSize x0 i)) -
        (∑ k : Fin (m + 1), f k xStar) ≤
        4 * (1 + Real.log 3) * ((m + 1 : ℕ) : ℝ) * L * D / Real.sqrt ((N : ℝ) + 2) :=
  theorem_incremental_subgradient_indexed hK hne hconv hD hL hdiam
    (fun _ => hsub) (fun _ => hspd) hx0 hxStar hstep_lo hstep_hi hN

end HorosphericalOpt

end Papers.arxiv_2608_13972
