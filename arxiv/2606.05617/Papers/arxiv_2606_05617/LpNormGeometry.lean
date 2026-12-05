module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani, "On Parallel and
   Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization",
   arXiv:2606.05617, https://arxiv.org/abs/2606.05617, DOI:
   https://doi.org/10.1016/j.cam.2026.118013. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $\ell_p$ Norm Geometry, Closest-Point Projections, and Polytope Hausdorff Distance

This module formalizes finite-dimensional $\ell_p$-norm geometry on `EuclideanSpace ℝ (Fin q)`
for norm-minimization outer-approximation algorithms in convex vector optimization: $\ell_p$ norms
and strict convexity of $z \mapsto \sum_i |z_i|^p$, $\ell_p$–$\ell_2$ norm equivalence, explicit
gradients away from $0$, closest-point $\ell_p$ projections with first-order variational
inequalities, vertex attainment of Hausdorff distance on polytopes, and $\ell_p$-Hausdorff
distances.

## Main declarations

In `namespace ConvexVectorOpt`:

- **$\ell_p$ norm**: `lpNorm`, `lpNorm_def`, `lpNorm_nonneg`, `lpNorm_zero`, `lpNorm_two`,
  `lpNorm_eq_sum`, `lpNorm_rpow_sum_eq`, `lpNorm_eq_zero_iff`, `lpNorm_pos_of_ne_zero`,
  `lpNorm_neg`, `lpNorm_smul`, `lpNorm_add_le`, `convexOn_lpNorm`, `continuous_lpNorm`,
  `strictConvexOn_lpNorm_rpow`.
- **Norm equivalence**: `lpLowerConst`, `lpLowerConst_def`, `lpUpperConst`, `lpUpperConst_def`,
  `lpLowerConst_pos`, `lpUpperConst_pos`, `lpLowerConst_mul_norm_le_lpNorm`,
  `lpNorm_le_lpUpperConst_mul_norm`.
- **$\ell_p$ gradient**: `lpNormGrad`, `lpNormGrad_def`, `lpNormGrad_two`, `norm_lpNormGrad_two`,
  `hasGradientAt_lpNorm`, `inner_lpNormGrad_self`, `inner_lpNormGrad_le`, `lpNormGrad_ne_zero`,
  `lpLowerConst_le_norm_lpNormGrad`, `norm_lpNormGrad_le_lpUpperConst`.
- **Metric, projection & Hausdorff distance**: `lpDist`, `lpDist_def`, `lpDist_nonneg`,
  `lpDist_two`, `lpDist_comm`, `lpDist_triangle`, `infLpDist`, `infLpDist_def`,
  `infLpDist_le_lpDist_of_mem`, `le_infLpDist`, `infLpDist_nonneg`, `infLpDist_two_eq_infDist`,
  `existsUnique_isMinOn_lpDist`, `lpProj`, `lpProj_mem`, `lpProj_isMinOn`,
  `lpProj_eq_of_isMinOn`, `infLpDist_eq_lpDist_lpProj`, `infDist_eq_dist_lpProj_two`,
  `lpProj_eq_self_of_mem`, `lpProj_ne_of_notMem`, `inner_lpNormGrad_sub_lpProj_nonneg`,
  `convexOn_infLpDist`, `exists_mem_extremePoints_isMaxOn_infLpDist`,
  `hausdorffDist_eq_directedHausdorffDist_of_subset`,
  `exists_mem_extremePoints_infDist_eq_hausdorffDist`, `lpHausdorffDist`, `lpHausdorffDist_def`,
  `lpHausdorffDist_nonneg`, `lpHausdorffDist_comm`, `lpHausdorffDist_two_eq_hausdorffDist`,
  `lpHausdorffDist_eq_sSup_infLpDist_of_subset`, `lpHausdorffDist_mono_left`,
  `lpLowerConst_mul_hausdorffDist_le_lpHausdorffDist`,
  `lpHausdorffDist_le_lpUpperConst_mul_hausdorffDist`.

## Source correspondence

Source paper: `main.tex` (`arXiv:2606.05617`).

- `\label{sec:prelim}`, `\label{eq:subproblem}`: `lpNorm`, `lpNormGrad`, `lpDist`, `infLpDist`,
  `lpProj`, `inner_lpNormGrad_sub_lpProj_nonneg`,
  `exists_mem_extremePoints_infDist_eq_hausdorffDist`.
- `\label{thm:rate}`, `\label{eq:batch-separation}`: `lpLowerConst`, `lpUpperConst`,
  `lpLowerConst_mul_norm_le_lpNorm`, `lpNorm_le_lpUpperConst_mul_norm`,
  `lpLowerConst_le_norm_lpNormGrad`, `norm_lpNormGrad_le_lpUpperConst`, `lpHausdorffDist`,
  `lpLowerConst_mul_hausdorffDist_le_lpHausdorffDist`,
  `lpHausdorffDist_le_lpUpperConst_mul_hausdorffDist`.

-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2606_05617.ConvexVectorOpt

/-! ### 1. The $\ell_p$ Norm and Strict Convexity -/

section LpNorm

/-- The $\ell_p$ norm on `EuclideanSpace ℝ (Fin q)`, defined via `PiLp (ENNReal.ofReal p)`. -/
noncomputable def lpNorm {q : ℕ} (p : ℝ) (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖

/-- Unfolding lemma for `ConvexVectorOpt.lpNorm`. -/
theorem lpNorm_def {q : ℕ} (p : ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    lpNorm p z = ‖WithLp.toLp (ENNReal.ofReal p) z.ofLp‖ := rfl

/-- Nonnegativity of `ConvexVectorOpt.lpNorm` for every real exponent `p`. -/
theorem lpNorm_nonneg {q : ℕ} (p : ℝ) (z : EuclideanSpace ℝ (Fin q)) : 0 ≤ lpNorm p z := by
  rcases (ENNReal.ofReal p).trichotomy with h0 | htop | hr
  · rw [lpNorm_def, h0, PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · exact absurd htop ENNReal.ofReal_ne_top
  · rw [lpNorm_def, PiLp.norm_eq_sum hr]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The $\ell_p$ norm of `0` vanishes for every real exponent `p`. -/
@[simp]
theorem lpNorm_zero {q : ℕ} (p : ℝ) : lpNorm p (0 : EuclideanSpace ℝ (Fin q)) = 0 := by
  rcases (ENNReal.ofReal p).trichotomy with h0 | htop | hr
  · rw [lpNorm_def, h0]
    change ‖(0 : PiLp 0 (fun _ : Fin q ↦ ℝ))‖ = 0
    rw [PiLp.norm_eq_card]; simp
  · exact absurd htop ENNReal.ofReal_ne_top
  · rw [lpNorm_def, PiLp.norm_eq_sum hr]; simp [hr.ne', Real.zero_rpow]

/-- For `p = 2`, `ConvexVectorOpt.lpNorm 2 z` coincides with the Euclidean norm `‖z‖`. -/
@[simp]
theorem lpNorm_two {q : ℕ} (z : EuclideanSpace ℝ (Fin q)) : lpNorm 2 z = ‖z‖ := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [lpNorm_def, h2]

/-- Explicit power-sum formula for `ConvexVectorOpt.lpNorm` when `0 < p`. -/
theorem lpNorm_eq_sum {q : ℕ} {p : ℝ} (hp : 0 < p) (z : EuclideanSpace ℝ (Fin q)) :
    lpNorm p z = (∑ i : Fin q, |z i| ^ p) ^ (1 / p) := by
  have hr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [lpNorm_def, PiLp.norm_eq_sum (hr.symm ▸ hp)]
  simp [hr, Real.norm_eq_abs]

/-- Sum-of-powers identity `lpNorm p z ^ p = ∑ i, |z i| ^ p` when `0 < p`. -/
theorem lpNorm_rpow_sum_eq {q : ℕ} {p : ℝ} (hp : 0 < p) (z : EuclideanSpace ℝ (Fin q)) :
    lpNorm p z ^ p = ∑ i : Fin q, |z i| ^ p := by
  rw [lpNorm_eq_sum hp z,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Point separation for `ConvexVectorOpt.lpNorm` when `1 ≤ p`. -/
theorem lpNorm_eq_zero_iff {q : ℕ} {p : ℝ} (hp : 1 ≤ p) {z : EuclideanSpace ℝ (Fin q)} :
    lpNorm p z = 0 ↔ z = 0 := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  rw [lpNorm_def, norm_eq_zero]
  refine ⟨fun h ↦ by ext i; exact congrArg (fun v : PiLp (ENNReal.ofReal p) _ ↦ v i) h,
    fun h ↦ by subst h; rfl⟩

/-- Strict positivity of `ConvexVectorOpt.lpNorm` away from zero when `1 ≤ p`. -/
theorem lpNorm_pos_of_ne_zero {q : ℕ} {p : ℝ} (hp : 1 ≤ p) {z : EuclideanSpace ℝ (Fin q)}
    (hz : z ≠ 0) : 0 < lpNorm p z :=
  lt_of_le_of_ne (lpNorm_nonneg p z) (Ne.symm ((lpNorm_eq_zero_iff hp).not.mpr hz))

/-- Evenness of `ConvexVectorOpt.lpNorm` under negation for every real exponent `p`. -/
@[simp]
theorem lpNorm_neg {q : ℕ} (p : ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    lpNorm p (-z) = lpNorm p z := by
  rcases le_or_gt p 0 with hp | hp
  · rw [lpNorm_def, lpNorm_def, ENNReal.ofReal_of_nonpos hp, PiLp.norm_eq_card, PiLp.norm_eq_card]
    simp
  · rw [lpNorm_eq_sum hp, lpNorm_eq_sum hp]; simp [abs_neg]

/-- Absolute homogeneity of `ConvexVectorOpt.lpNorm` when `1 ≤ p`. -/
theorem lpNorm_smul {q : ℕ} {p : ℝ} (hp : 1 ≤ p) (c : ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    lpNorm p (c • z) = |c| * lpNorm p z := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  rw [lpNorm_def, show WithLp.toLp (ENNReal.ofReal p) (c • z).ofLp =
      c • WithLp.toLp (ENNReal.ofReal p) z.ofLp from rfl, norm_smul, Real.norm_eq_abs, lpNorm_def]

/-- Triangle inequality (subadditivity) for `ConvexVectorOpt.lpNorm` when `1 ≤ p`. -/
theorem lpNorm_add_le {q : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin q)) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
  rw [lpNorm_def, show WithLp.toLp (ENNReal.ofReal p) (x + y).ofLp =
      WithLp.toLp (ENNReal.ofReal p) x.ofLp + WithLp.toLp (ENNReal.ofReal p) y.ofLp from rfl]
  exact norm_add_le _ _

/-- Global convexity of `ConvexVectorOpt.lpNorm p` when `1 ≤ p`. -/
theorem convexOn_lpNorm {q : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm (q := q) p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc lpNorm p (a • x + b • y)
      ≤ lpNorm p (a • x) + lpNorm p (b • y) := lpNorm_add_le hp _ _
    _ = a • lpNorm p x + b • lpNorm p y := by
        rw [lpNorm_smul hp, lpNorm_smul hp, abs_of_nonneg ha, abs_of_nonneg hb,
          smul_eq_mul, smul_eq_mul]

/-- Global continuity of `ConvexVectorOpt.lpNorm p` when `1 ≤ p`. -/
theorem continuous_lpNorm {q : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    Continuous (lpNorm (q := q) p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [show lpNorm (q := q) p = fun z ↦ (∑ i : Fin q, |z i| ^ p) ^ (1 / p) from
    funext (lpNorm_eq_sum hp0)]
  have hterm : ∀ i : Fin q, Continuous (fun z : EuclideanSpace ℝ (Fin q) ↦ |z i| ^ p) :=
    fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).rpow_const (fun _ ↦ Or.inr hp0.le)
  have hsum : Continuous (fun z : EuclideanSpace ℝ (Fin q) ↦ ∑ i : Fin q, |z i| ^ p) := by fun_prop
  exact hsum.rpow_const (fun _ ↦ Or.inr (one_div_nonneg.mpr hp0.le))

private lemma strictConvexOn_abs_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ |t| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases habs : |x| = |y|
  · have hy : y = -x := by
      rcases abs_eq_abs.mp habs with rfl | h
      · exact False.elim (hxy rfl)
      · linarith
    have hx0 : x ≠ 0 := fun hx0 ↦ by subst hx0; simp at hy; exact hxy hy.symm
    subst hy
    have hlt1 : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hrpow_lt : |a - b| ^ p < 1 := by simpa using Real.rpow_lt_rpow (abs_nonneg _) hlt1 hp0
    calc |a * x + b * -x| ^ p
        = |a - b| ^ p * |x| ^ p := by
          rw [show a * x + b * -x = (a - b) * x by ring, abs_mul,
            Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      _ < 1 * |x| ^ p := mul_lt_mul_of_pos_right hrpow_lt (Real.rpow_pos_of_pos (abs_pos.mpr hx0) p)
      _ = a * |x| ^ p + b * |-x| ^ p := by rw [abs_neg, ← add_mul, hab, one_mul]
  · have htri : |a * x + b * y| ≤ a * |x| + b * |y| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb])
    have hsc : (a * |x| + b * |y|) ^ p < a * |x| ^ p + b * |y| ^ p := by
      simpa [smul_eq_mul] using
        (strictConvexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) habs ha hb hab
    exact (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans_lt hsc

/-- Strict convexity of the $p$-th power coordinate sum `z ↦ ∑ i, |z i| ^ p` on
`EuclideanSpace ℝ (Fin q)` when `1 < p`. -/
theorem strictConvexOn_lpNorm_rpow {q : ℕ} {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin q) ↦ ∑ i : Fin q, |z i| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin q, x i₀ ≠ y i₀ := by
    by_contra hall; push Not at hall; exact hxy (by ext i; exact hall i)
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin q)),
      |(a • x + b • y) i| ^ p ≤ a * |x i| ^ p + b * |y i| ^ p := fun i _ ↦ by
    simpa [smul_eq_mul] using (strictConvexOn_abs_rpow hp).convexOn.2
      (Set.mem_univ (x i)) (Set.mem_univ (y i)) ha.le hb.le hab
  have hlt : |(a • x + b • y) i₀| ^ p < a * |x i₀| ^ p + b * |y i₀| ^ p := by
    simpa [smul_eq_mul] using (strictConvexOn_abs_rpow hp).2
      (Set.mem_univ (x i₀)) (Set.mem_univ (y i₀)) hi₀ ha hb hab
  calc ∑ i : Fin q, |(a • x + b • y) i| ^ p
      < ∑ i : Fin q, (a * |x i| ^ p + b * |y i| ^ p) :=
        Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ i₀, hlt⟩
    _ = a • (∑ i : Fin q, |x i| ^ p) + b • (∑ i : Fin q, |y i| ^ p) := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]

end LpNorm

/-! ### 2. $\ell_p$–$\ell_2$ Norm Equivalence -/

section NormEquiv

/-- Lower $\ell_p$–$\ell_2$ equivalence constant $q^{-1/2}$. -/
noncomputable def lpLowerConst (q : ℕ) : ℝ := (q : ℝ) ^ (-(1 / 2 : ℝ))

/-- Unfolding lemma for `ConvexVectorOpt.lpLowerConst`. -/
theorem lpLowerConst_def (q : ℕ) : lpLowerConst q = (q : ℝ) ^ (-(1 / 2 : ℝ)) := rfl

/-- Upper $\ell_p$–$\ell_2$ equivalence constant $q^{1/p}$. -/
noncomputable def lpUpperConst (p : ℝ) (q : ℕ) : ℝ := (q : ℝ) ^ (1 / p)

/-- Unfolding lemma for `ConvexVectorOpt.lpUpperConst`. -/
theorem lpUpperConst_def (p : ℝ) (q : ℕ) : lpUpperConst p q = (q : ℝ) ^ (1 / p) := rfl

/-- Strict positivity of `ConvexVectorOpt.lpLowerConst q` when `0 < q`. -/
theorem lpLowerConst_pos {q : ℕ} (hq : 0 < q) : 0 < lpLowerConst q :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _

/-- Strict positivity of `ConvexVectorOpt.lpUpperConst p q` when `0 < p` and `0 < q`. -/
theorem lpUpperConst_pos {p : ℝ} {q : ℕ} (hp : 0 < p) (hq : 0 < q) : 0 < lpUpperConst p q :=
  zero_lt_one.trans_le (Real.one_le_rpow (Nat.one_le_cast.mpr hq) (one_div_nonneg.mpr hp.le))

/-- Lower $\ell_p$–$\ell_2$ equivalence: `lpLowerConst q * ‖z‖ ≤ lpNorm p z` for `1 ≤ p` and
`0 < q`. -/
theorem lpLowerConst_mul_norm_le_lpNorm {q : ℕ} {p : ℝ} (hp : 1 ≤ p) (hq : 0 < q)
    (z : EuclideanSpace ℝ (Fin q)) : lpLowerConst q * ‖z‖ ≤ lpNorm p z := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hcoord : ∀ i : Fin q, |z i| ≤ lpNorm p z := fun i ↦ by
    have hle : |z i| ^ p ≤ ∑ j : Fin q, |z j| ^ p :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
    rw [← lpNorm_rpow_sum_eq hp0 z] at hle
    exact (Real.rpow_le_rpow_iff (abs_nonneg _) (lpNorm_nonneg p z) hp0).mp hle
  have hsq : ‖z‖ ^ 2 ≤ (q : ℝ) * lpNorm p z ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin q, z i ^ 2 = ∑ i : Fin q, |z i| ^ 2 := by simp_rw [sq_abs]
      _ ≤ ∑ _i : Fin q, lpNorm p z ^ 2 := Finset.sum_le_sum fun i _ ↦ by gcongr; exact hcoord i
      _ = (q : ℝ) * lpNorm p z ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsqrt : ‖z‖ ≤ (q : ℝ) ^ (1 / 2 : ℝ) * lpNorm p z := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_mul (Nat.cast_nonneg q),
      Real.sqrt_sq (lpNorm_nonneg p z), Real.sqrt_eq_rpow] at h
  have hqpos : 0 < (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _
  calc lpLowerConst q * ‖z‖
      ≤ lpLowerConst q * ((q : ℝ) ^ (1 / 2 : ℝ) * lpNorm p z) :=
        mul_le_mul_of_nonneg_left hsqrt (lpLowerConst_pos hq).le
    _ = lpLowerConst q * (q : ℝ) ^ (1 / 2 : ℝ) * lpNorm p z := by ring
    _ = lpNorm p z := by
        rw [lpLowerConst_def, Real.rpow_neg (Nat.cast_nonneg q), inv_mul_cancel₀ hqpos.ne',
          one_mul]

/-- Upper $\ell_p$–$\ell_2$ equivalence: `lpNorm p z ≤ lpUpperConst p q * ‖z‖` for `1 ≤ p` and
`0 < q`. -/
theorem lpNorm_le_lpUpperConst_mul_norm {q : ℕ} {p : ℝ} (hp : 1 ≤ p) (hq : 0 < q)
    (z : EuclideanSpace ℝ (Fin q)) : lpNorm p z ≤ lpUpperConst p q * ‖z‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hrhs_nn : 0 ≤ lpUpperConst p q * ‖z‖ :=
    mul_nonneg (lpUpperConst_pos hp0 hq).le (norm_nonneg z)
  have hpow : lpNorm p z ^ p ≤ (lpUpperConst p q * ‖z‖) ^ p := by
    rw [lpNorm_rpow_sum_eq hp0 z, Real.mul_rpow (lpUpperConst_pos hp0 hq).le (norm_nonneg z),
      lpUpperConst_def, ← Real.rpow_mul (Nat.cast_nonneg q), one_div_mul_cancel hp0.ne',
      Real.rpow_one]
    calc ∑ i : Fin q, |z i| ^ p
        ≤ ∑ _i : Fin q, ‖z‖ ^ p := Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow
          (abs_nonneg _) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i) hp0.le
      _ = (q : ℝ) * ‖z‖ ^ p := by simp [Finset.sum_const, nsmul_eq_mul]
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p z) hrhs_nn hp0).mp hpow

end NormEquiv

/-! ### 3. The $\ell_p$ Gradient -/

section LpGrad

/-- Explicit gradient vector of the $\ell_p$ norm on `EuclideanSpace ℝ (Fin q)` away from `0`. -/
noncomputable def lpNormGrad {q : ℕ} (p : ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i ↦ (lpNorm p z) ^ (1 - p) *
    ((if z i = 0 then 0 else if 0 < z i then (1 : ℝ) else -1) * |z i| ^ (p - 1)))

/-- Unfolding lemma for `ConvexVectorOpt.lpNormGrad`. -/
theorem lpNormGrad_def {q : ℕ} (p : ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    lpNormGrad p z = WithLp.toLp 2 (fun i ↦ (lpNorm p z) ^ (1 - p) *
      ((if z i = 0 then 0 else if 0 < z i then (1 : ℝ) else -1) * |z i| ^ (p - 1))) := rfl

private lemma sign_mul_abs (t : ℝ) :
    (if t = 0 then 0 else if 0 < t then (1 : ℝ) else -1) * |t| = t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [ht.ne, not_lt.mpr ht.le, abs_of_neg ht]
  · simp
  · simp [ht.ne', ht, abs_of_pos ht]

private lemma rpow_sub_two_mul_eq (p t : ℝ) :
    |t| ^ (p - 2) * t =
      (if t = 0 then 0 else if 0 < t then (1 : ℝ) else -1) * |t| ^ (p - 1) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have hpow : |t| ^ (p - 2) * |t| = |t| ^ (p - 1) := by
      conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
      rw [Real.rpow_add (abs_pos.mpr ht0), Real.rpow_one]
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · simp only [ht0, ↓reduceIte, not_lt.mpr htneg.le, neg_mul, one_mul]
      calc |t| ^ (p - 2) * t = -(|t| ^ (p - 2) * |t|) := by rw [abs_of_neg htneg]; ring
        _ = -(|t| ^ (p - 1)) := by rw [hpow]
    · simp only [ht0, ↓reduceIte, htpos, one_mul]
      calc |t| ^ (p - 2) * t = |t| ^ (p - 2) * |t| := by rw [abs_of_pos htpos]
        _ = |t| ^ (p - 1) := hpow

private lemma sign_mul_abs_rpow_mul {p : ℝ} (hp : 1 < p) (t : ℝ) :
    ((if t = 0 then 0 else if 0 < t then (1 : ℝ) else -1) * |t| ^ (p - 1)) * t = |t| ^ p := by
  by_cases ht0 : t = 0
  · subst ht0; simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hpow : |t| ^ (p - 1) * |t| = |t| ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add (abs_pos.mpr ht0), Real.rpow_one]
    rw [mul_assoc, mul_comm (|t| ^ (p - 1)) t, ← mul_assoc]
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · simp only [ht0, ↓reduceIte, not_lt.mpr htneg.le, neg_one_mul]
      calc -t * |t| ^ (p - 1) = |t| * |t| ^ (p - 1) := by rw [abs_of_neg htneg]
        _ = |t| ^ (p - 1) * |t| := mul_comm _ _
        _ = |t| ^ p := hpow
    · simp only [ht0, ↓reduceIte, htpos, one_mul]
      calc t * |t| ^ (p - 1) = |t| * |t| ^ (p - 1) := by rw [abs_of_pos htpos]
        _ = |t| ^ (p - 1) * |t| := mul_comm _ _
        _ = |t| ^ p := hpow

/-- For `p = 2` and `z ≠ 0`, `ConvexVectorOpt.lpNormGrad 2 z` equals `‖z‖⁻¹ • z`. -/
theorem lpNormGrad_two {q : ℕ} {z : EuclideanSpace ℝ (Fin q)} (hz : z ≠ 0) :
    lpNormGrad 2 z = ‖z‖⁻¹ • z := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hrpow : ‖z‖ ^ (1 - (2 : ℝ)) = ‖z‖⁻¹ := by
    rw [Real.rpow_sub hnorm, Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq, div_mul_eq_div_div, div_self hnorm.ne', one_div]
  ext i
  rw [lpNormGrad_def, PiLp.smul_apply, smul_eq_mul, lpNorm_two, hrpow]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact congrArg (_ * ·) (sign_mul_abs (z i))

/-- For `p = 2` and `z ≠ 0`, `ConvexVectorOpt.lpNormGrad 2 z` is a unit vector. -/
theorem norm_lpNormGrad_two {q : ℕ} {z : EuclideanSpace ℝ (Fin q)} (hz : z ≠ 0) :
    ‖lpNormGrad 2 z‖ = 1 := by
  rw [lpNormGrad_two hz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Fréchet gradient of `ConvexVectorOpt.lpNorm p` at any `z ≠ 0` when `1 < p`. -/
theorem hasGradientAt_lpNorm {q : ℕ} {p : ℝ} (hp : 1 < p) {z : EuclideanSpace ℝ (Fin q)}
    (hz : z ≠ 0) : HasGradientAt (lpNorm p) (lpNormGrad p z) z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_pos : 0 < lpNorm p z := lpNorm_pos_of_ne_zero hp.le hz
  let S : EuclideanSpace ℝ (Fin q) → ℝ := fun x ↦ ∑ i : Fin q, |x i| ^ p
  have hS_fderiv : HasFDerivAt S
      (∑ i : Fin q, (p * |z i| ^ (p - 2) * z i) • EuclideanSpace.proj (𝕜 := ℝ) i) z :=
    HasFDerivAt.fun_sum fun i _ ↦ by
      convert (hasDerivAt_abs_rpow (z i) hp).comp_hasFDerivAt z
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt; rfl
  have hSz_eq : S z = lpNorm p z ^ p := (lpNorm_rpow_sum_eq hp0 z).symm
  have hSz_pos : 0 < S z := hSz_eq.symm ▸ Real.rpow_pos_of_pos hn_pos p
  have hrpow_fderiv : HasFDerivAt (fun x ↦ S x ^ (1 / p))
      ((1 / p * S z ^ (1 / p - 1)) •
        ∑ i : Fin q, (p * |z i| ^ (p - 2) * z i) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
    convert (Real.hasDerivAt_rpow_const (p := 1 / p) (Or.inl hSz_pos.ne')).comp_hasFDerivAt z
      hS_fderiv; rfl
  rw [show (fun x : EuclideanSpace ℝ (Fin q) ↦ S x ^ (1 / p)) = lpNorm p from
    funext fun x ↦ (lpNorm_eq_sum hp0 x).symm] at hrpow_fderiv
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hrpow_fderiv using 1
  ext y
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Real.inner_apply,
    smul_apply, FunLike.coe_sum, Finset.sum_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    lpNormGrad_def]
  have hscale : (1 / p) * S z ^ (1 / p - 1) * p = lpNorm p z ^ (1 - p) := by
    rw [mul_assoc, mul_comm (S z ^ (1 / p - 1)) p, ← mul_assoc, one_div_mul_cancel hp0.ne',
      one_mul, hSz_eq, ← Real.rpow_mul hn_pos.le]
    congr 1; field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc lpNorm p z ^ (1 - p) *
        ((if z i = 0 then 0 else if 0 < z i then (1 : ℝ) else -1) * |z i| ^ (p - 1)) * y i
      = ((1 / p) * S z ^ (1 / p - 1) * p) * (|z i| ^ (p - 2) * z i) * y i := by
        rw [hscale, rpow_sub_two_mul_eq p (z i)]
    _ = (1 / p) * S z ^ (1 / p - 1) * (p * |z i| ^ (p - 2) * z i * y i) := by ring

/-- Euler identity `inner ℝ (lpNormGrad p z) z = lpNorm p z` when `1 < p` and `z ≠ 0`. -/
theorem inner_lpNormGrad_self {q : ℕ} {p : ℝ} (hp : 1 < p) {z : EuclideanSpace ℝ (Fin q)}
    (hz : z ≠ 0) : inner ℝ (lpNormGrad p z) z = lpNorm p z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_pos : 0 < lpNorm p z := lpNorm_pos_of_ne_zero hp.le hz
  simp only [PiLp.inner_apply, Real.inner_apply, lpNormGrad_def]
  calc ∑ i : Fin q, lpNorm p z ^ (1 - p) *
        ((if z i = 0 then 0 else if 0 < z i then (1 : ℝ) else -1) * |z i| ^ (p - 1)) * z i
      = lpNorm p z ^ (1 - p) * ∑ i : Fin q,
          ((if z i = 0 then 0 else if 0 < z i then (1 : ℝ) else -1) * |z i| ^ (p - 1)) * z i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = lpNorm p z ^ (1 - p) * ∑ i : Fin q, |z i| ^ p :=
        congrArg _ (Finset.sum_congr rfl fun i _ ↦ sign_mul_abs_rpow_mul hp (z i))
    _ = lpNorm p z ^ (1 - p) * lpNorm p z ^ p := by rw [lpNorm_rpow_sum_eq hp0 z]
    _ = lpNorm p z := by rw [← Real.rpow_add hn_pos]; simp

/-- Dual-norm bound `inner ℝ (lpNormGrad p z) x ≤ lpNorm p x` when `1 < p` and `z ≠ 0`. -/
theorem inner_lpNormGrad_le {q : ℕ} {p : ℝ} (hp : 1 < p) {z : EuclideanSpace ℝ (Fin q)}
    (hz : z ≠ 0) (x : EuclideanSpace ℝ (Fin q)) : inner ℝ (lpNormGrad p z) x ≤ lpNorm p x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn_pos : 0 < lpNorm p z := lpNorm_pos_of_ne_zero hp.le hz
  let q' : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q' := Real.HolderConjugate.conjExponent hp
  let s : Fin q → ℝ := fun i ↦
    (if z i = 0 then 0 else if 0 < z i then (1 : ℝ) else -1) * |z i| ^ (p - 1)
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ s (fun i ↦ x i) hpq.symm
  have hs_abs : ∀ i : Fin q, |s i| ^ q' = |z i| ^ p := fun i ↦ by
    have hsi : |s i| = |z i| ^ (p - 1) := by
      dsimp only [s]; by_cases hi0 : z i = 0
      · simp [hi0, Real.zero_rpow (sub_pos.mpr hp).ne']
      · by_cases hipos : 0 < z i <;>
          simp [hi0, hipos, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [hsi, ← Real.rpow_mul (abs_nonneg _), show (p - 1) * q' = p by dsimp [q']; field_simp]
  have hs_norm : (∑ i : Fin q, |s i| ^ q') ^ (1 / q') = lpNorm p z ^ (p - 1) := by
    simp_rw [hs_abs, ← lpNorm_rpow_sum_eq hp0 z, ← Real.rpow_mul hn_pos.le]
    congr 1; dsimp [q']; field_simp
  rw [hs_norm, (lpNorm_eq_sum hp0 x).symm] at hholder
  have hinner : inner ℝ (lpNormGrad p z) x = lpNorm p z ^ (1 - p) * ∑ i : Fin q, s i * x i := by
    simp only [PiLp.inner_apply, Real.inner_apply, lpNormGrad_def, s]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  calc inner ℝ (lpNormGrad p z) x
      = lpNorm p z ^ (1 - p) * ∑ i : Fin q, s i * x i := hinner
    _ ≤ lpNorm p z ^ (1 - p) * (lpNorm p z ^ (p - 1) * lpNorm p x) :=
        mul_le_mul_of_nonneg_left hholder (Real.rpow_nonneg hn_pos.le _)
    _ = lpNorm p x := by
        rw [← mul_assoc, ← Real.rpow_add hn_pos, show (1 - p) + (p - 1) = 0 by ring,
          Real.rpow_zero, one_mul]

/-- Nonvanishing of `ConvexVectorOpt.lpNormGrad p z` when `1 < p` and `z ≠ 0`. -/
theorem lpNormGrad_ne_zero {q : ℕ} {p : ℝ} (hp : 1 < p) {z : EuclideanSpace ℝ (Fin q)}
    (hz : z ≠ 0) : lpNormGrad p z ≠ 0 := fun h0 ↦ by
  have hinner : inner ℝ (lpNormGrad p z) z = 0 := by rw [h0, inner_zero_left]
  rw [inner_lpNormGrad_self hp hz] at hinner
  exact (lpNorm_pos_of_ne_zero hp.le hz).ne' hinner

/-- Lower Euclidean norm bound `lpLowerConst q ≤ ‖lpNormGrad p z‖` (`1 < p`, `0 < q`, `z ≠ 0`). -/
theorem lpLowerConst_le_norm_lpNormGrad {q : ℕ} {p : ℝ} (hp : 1 < p) (hq : 0 < q)
    {z : EuclideanSpace ℝ (Fin q)} (hz : z ≠ 0) : lpLowerConst q ≤ ‖lpNormGrad p z‖ := by
  have hle : lpLowerConst q * ‖z‖ ≤ ‖lpNormGrad p z‖ * ‖z‖ := calc
    lpLowerConst q * ‖z‖ ≤ lpNorm p z := lpLowerConst_mul_norm_le_lpNorm hp.le hq z
    _ = inner ℝ (lpNormGrad p z) z := (inner_lpNormGrad_self hp hz).symm
    _ ≤ ‖lpNormGrad p z‖ * ‖z‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hz)

/-- Upper Euclidean norm bound `‖lpNormGrad p z‖ ≤ lpUpperConst p q` (`1 < p`, `0 < q`, `z ≠ 0`). -/
theorem norm_lpNormGrad_le_lpUpperConst {q : ℕ} {p : ℝ} (hp : 1 < p) (hq : 0 < q)
    {z : EuclideanSpace ℝ (Fin q)} (hz : z ≠ 0) : ‖lpNormGrad p z‖ ≤ lpUpperConst p q := by
  have hle : ‖lpNormGrad p z‖ * ‖lpNormGrad p z‖ ≤ lpUpperConst p q * ‖lpNormGrad p z‖ := calc
    ‖lpNormGrad p z‖ * ‖lpNormGrad p z‖ = ‖lpNormGrad p z‖ ^ 2 := (sq _).symm
    _ = inner ℝ (lpNormGrad p z) (lpNormGrad p z) := (real_inner_self_eq_norm_sq _).symm
    _ ≤ lpNorm p (lpNormGrad p z) := inner_lpNormGrad_le hp hz _
    _ ≤ lpUpperConst p q * ‖lpNormGrad p z‖ := lpNorm_le_lpUpperConst_mul_norm hp.le hq _
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr (lpNormGrad_ne_zero hp hz))

end LpGrad

/-! ### 4. Closest-Point Projection and Hausdorff Distance Geometry -/

section LpDistAndProj

/-- The $\ell_p$ distance between two points in `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def lpDist {q : ℕ} (p : ℝ) (x y : EuclideanSpace ℝ (Fin q)) : ℝ := lpNorm p (x - y)

/-- Unfolding lemma for `ConvexVectorOpt.lpDist`. -/
theorem lpDist_def {q : ℕ} (p : ℝ) (x y : EuclideanSpace ℝ (Fin q)) :
    lpDist p x y = lpNorm p (x - y) := rfl

/-- Nonnegativity of `ConvexVectorOpt.lpDist`. -/
theorem lpDist_nonneg {q : ℕ} (p : ℝ) (x y : EuclideanSpace ℝ (Fin q)) : 0 ≤ lpDist p x y :=
  lpNorm_nonneg p _

/-- For `p = 2`, `ConvexVectorOpt.lpDist 2 x y` coincides with the Euclidean distance `dist x y`. -/
@[simp]
theorem lpDist_two {q : ℕ} (x y : EuclideanSpace ℝ (Fin q)) : lpDist 2 x y = dist x y := by
  rw [lpDist_def, lpNorm_two, dist_eq_norm]

/-- Symmetry of `ConvexVectorOpt.lpDist` when `1 ≤ p`. -/
theorem lpDist_comm {q : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin q)) :
    lpDist p x y = lpDist p y x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [lpDist_def, lpDist_def, lpNorm_eq_sum hp0, lpNorm_eq_sum hp0]
  refine congrArg (· ^ (1 / p)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp [abs_sub_comm]

/-- Triangle inequality for `ConvexVectorOpt.lpDist` when `1 ≤ p`. -/
theorem lpDist_triangle {q : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y z : EuclideanSpace ℝ (Fin q)) :
    lpDist p x z ≤ lpDist p x y + lpDist p y z := by
  rw [lpDist_def, lpDist_def, lpDist_def, show x - z = (x - y) + (y - z) by abel]
  exact lpNorm_add_le hp _ _

/-- Infimal $\ell_p$ distance from a point `x` to a set `A` in `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def infLpDist {q : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) : ℝ :=
  sInf ((lpDist p x ·) '' A)

/-- Unfolding lemma for `ConvexVectorOpt.infLpDist`. -/
theorem infLpDist_def {q : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) : infLpDist p x A = sInf ((lpDist p x ·) '' A) := rfl

private lemma bddBelow_lpDist_image {q : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) : BddBelow ((lpDist p x ·) '' A) :=
  ⟨0, by rintro _ ⟨a, _, rfl⟩; exact lpDist_nonneg p x a⟩

/-- Upper bound on `ConvexVectorOpt.infLpDist` by the distance to any member of `A`. -/
theorem infLpDist_le_lpDist_of_mem {q : ℕ} {p : ℝ} {x y : EuclideanSpace ℝ (Fin q)}
    {A : Set (EuclideanSpace ℝ (Fin q))} (hy : y ∈ A) : infLpDist p x A ≤ lpDist p x y :=
  csInf_le (bddBelow_lpDist_image p x A) ⟨y, hy, rfl⟩

/-- Lower-bound characterization of `ConvexVectorOpt.infLpDist` when `A` is nonempty. -/
theorem le_infLpDist {q : ℕ} {p : ℝ} {x : EuclideanSpace ℝ (Fin q)}
    {A : Set (EuclideanSpace ℝ (Fin q))} (hAne : A.Nonempty) {r : ℝ} :
    r ≤ infLpDist p x A ↔ ∀ a ∈ A, r ≤ lpDist p x a := by
  rw [infLpDist_def, le_csInf_iff (bddBelow_lpDist_image p x A) (hAne.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Nonnegativity of `ConvexVectorOpt.infLpDist`. -/
theorem infLpDist_nonneg {q : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) : 0 ≤ infLpDist p x A :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ lpDist_nonneg p _ _

/-- For `p = 2`, `ConvexVectorOpt.infLpDist 2 x A` coincides with `Metric.infDist x A`. -/
@[simp]
theorem infLpDist_two_eq_infDist {q : ℕ} (x : EuclideanSpace ℝ (Fin q))
    (A : Set (EuclideanSpace ℝ (Fin q))) : infLpDist 2 x A = Metric.infDist x A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp [infLpDist_def]
  · rw [infLpDist_def]; simp_rw [lpDist_two]
    exact (Metric.isGLB_infDist hAne).csInf_eq (hAne.image _)

private lemma abs_infLpDist_sub_le {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hAne : A.Nonempty)
    (x y : EuclideanSpace ℝ (Fin q)) :
    |infLpDist p x A - infLpDist p y A| ≤ lpDist p x y := by
  have hle : ∀ u v : EuclideanSpace ℝ (Fin q), infLpDist p u A ≤ lpDist p u v + infLpDist p v A :=
    fun u v ↦ by
      rw [← sub_le_iff_le_add', le_infLpDist hAne]
      intro a ha
      linarith [lpDist_triangle hp u v a, infLpDist_le_lpDist_of_mem (p := p) (x := u) ha]
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hle x y], by linarith [hle y x, lpDist_comm hp x y]⟩

private lemma continuous_infLpDist {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A : Set (EuclideanSpace ℝ (Fin q))) : Continuous (fun v ↦ infLpDist p v A) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [infLpDist_def, image_empty, Real.sInf_empty]; exact continuous_const
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [show (fun v : EuclideanSpace ℝ (Fin 0) ↦ infLpDist p v A) = fun _ ↦ infLpDist p 0 A
        from funext fun v ↦ by rw [Subsingleton.elim v 0]]; exact continuous_const
    · have hLip : LipschitzWith ⟨lpUpperConst p q,
          (lpUpperConst_pos (zero_lt_one.trans_le hp) hq).le⟩ (fun v ↦ infLpDist p v A) := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        rw [Real.dist_eq, dist_eq_norm]
        exact (abs_infLpDist_sub_le hp hAne x y).trans
          (lpNorm_le_lpUpperConst_mul_norm hp hq (x - y))
      exact hLip.continuous

private lemma strictConvexOn_lpDist_rpow {q : ℕ} {p : ℝ} (hp : 1 < p)
    (v : EuclideanSpace ℝ (Fin q)) :
    StrictConvexOn ℝ Set.univ
      (fun a : EuclideanSpace ℝ (Fin q) ↦ ∑ i : Fin q, |(a - v) i| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hcomb : a • (x - v) + b • (y - v) = (a • x + b • y) - v := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  simpa only [hcomb] using (strictConvexOn_lpNorm_rpow hp).2 (Set.mem_univ (x - v))
    (Set.mem_univ (y - v)) (fun h ↦ hxy (sub_left_inj.mp h)) ha hb hab

private lemma eq_of_isMinOn_lpDist {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hAconv : Convex ℝ A)
    {v y₁ y₂ : EuclideanSpace ℝ (Fin q)} (hy₁ : y₁ ∈ A) (hy₂ : y₂ ∈ A)
    (hmin₁ : IsMinOn (lpDist p v) A y₁) (hmin₂ : IsMinOn (lpDist p v) A y₂) : y₁ = y₂ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let f : EuclideanSpace ℝ (Fin q) → ℝ := fun a ↦ ∑ i : Fin q, |(a - v) i| ^ p
  have hf_eq : ∀ a : EuclideanSpace ℝ (Fin q), f a = lpDist p v a ^ p := fun a ↦ by
    rw [lpDist_def, ← lpNorm_neg p (v - a), neg_sub]; exact (lpNorm_rpow_sum_eq hp0 (a - v)).symm
  have hmin : ∀ {y}, IsMinOn (lpDist p v) A y → IsMinOn f A y := fun hymin a ha ↦ by
    dsimp only [Set.mem_ofPred_eq]; rw [hf_eq, hf_eq a]
    exact Real.rpow_le_rpow (lpDist_nonneg p v _) (hymin ha) hp0.le
  exact ((strictConvexOn_lpDist_rpow hp v).subset (Set.subset_univ A) hAconv).eq_of_isMinOn
    (hmin hmin₁) (hmin hmin₂) hy₁ hy₂

/-- Existence and uniqueness of the $\ell_p$ closest point in a nonempty compact convex set `A`
when `1 < p`. -/
theorem existsUnique_isMinOn_lpDist {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (v : EuclideanSpace ℝ (Fin q)) :
    ∃! y ∈ A, ∀ a ∈ A, lpDist p v y ≤ lpDist p v a := by
  obtain ⟨y, hy, hmin⟩ := hA.exists_isMinOn hAne
    ((continuous_lpNorm hp.le).comp (continuous_const.sub continuous_id)).continuousOn
  exact ⟨y, ⟨hy, hmin⟩, fun z ⟨hz, hzmin⟩ ↦ eq_of_isMinOn_lpDist hp hAconv hz hy hzmin hmin⟩

/-- Closest-point $\ell_p$ projection onto `A`, chosen as a minimizer of `lpDist p v` over `A`. -/
noncomputable def lpProj {q : ℕ} (p : ℝ) (A : Set (EuclideanSpace ℝ (Fin q)))
    (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  Classical.epsilon (fun y ↦ y ∈ A ∧ IsMinOn (lpDist p v) A y)

private lemma lpProj_spec {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (v : EuclideanSpace ℝ (Fin q)) :
    lpProj p A v ∈ A ∧ IsMinOn (lpDist p v) A (lpProj p A v) :=
  Classical.epsilon_spec (hA.exists_isMinOn hAne
    ((continuous_lpNorm hp).comp (continuous_const.sub continuous_id)).continuousOn)

/-- The $\ell_p$ projection `ConvexVectorOpt.lpProj p A v` lies in `A` whenever `1 ≤ p` and `A`
is nonempty and compact. -/
theorem lpProj_mem {q : ℕ} {p : ℝ} (hp : 1 ≤ p) {A : Set (EuclideanSpace ℝ (Fin q))}
    (hA : IsCompact A) (hAne : A.Nonempty) (v : EuclideanSpace ℝ (Fin q)) : lpProj p A v ∈ A :=
  (lpProj_spec hp hA hAne v).1

/-- Minimality of `ConvexVectorOpt.lpProj p A v` on `A` for `lpDist p v` when `1 ≤ p` and `A` is
nonempty and compact. -/
theorem lpProj_isMinOn {q : ℕ} {p : ℝ} (hp : 1 ≤ p) {A : Set (EuclideanSpace ℝ (Fin q))}
    (hA : IsCompact A) (hAne : A.Nonempty) (v : EuclideanSpace ℝ (Fin q)) :
    IsMinOn (lpDist p v) A (lpProj p A v) :=
  (lpProj_spec hp hA hAne v).2

/-- Uniqueness characterization of `ConvexVectorOpt.lpProj p A v` on a convex set `A` when
`1 < p`. -/
theorem lpProj_eq_of_isMinOn {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hAconv : Convex ℝ A)
    {v y : EuclideanSpace ℝ (Fin q)} (hy : y ∈ A) (hmin : IsMinOn (lpDist p v) A y) :
    lpProj p A v = y := by
  have hspec := Classical.epsilon_spec (p := fun y ↦ y ∈ A ∧ IsMinOn (lpDist p v) A y) ⟨y, hy, hmin⟩
  exact eq_of_isMinOn_lpDist hp hAconv hspec.1 hy hspec.2 hmin

/-- Attainment of `ConvexVectorOpt.infLpDist p v A` at `ConvexVectorOpt.lpProj p A v` when `1 ≤ p`
and `A` is nonempty and compact. -/
theorem infLpDist_eq_lpDist_lpProj {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (v : EuclideanSpace ℝ (Fin q)) : infLpDist p v A = lpDist p v (lpProj p A v) :=
  le_antisymm (infLpDist_le_lpDist_of_mem (lpProj_mem hp hA hAne v))
    ((le_infLpDist hAne).mpr (lpProj_isMinOn hp hA hAne v))

/-- Attainment of `Metric.infDist v A` at `ConvexVectorOpt.lpProj 2 A v` when `A` is nonempty and
compact. -/
theorem infDist_eq_dist_lpProj_two {q : ℕ} {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A)
    (hAne : A.Nonempty) (v : EuclideanSpace ℝ (Fin q)) :
    Metric.infDist v A = dist v (lpProj 2 A v) := by
  rw [← infLpDist_two_eq_infDist, infLpDist_eq_lpDist_lpProj (by norm_num) hA hAne v, lpDist_two]

/-- For any point `v ∈ A`, `ConvexVectorOpt.lpProj p A v = v` when `1 ≤ p` and `A` is compact. -/
theorem lpProj_eq_self_of_mem {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) {v : EuclideanSpace ℝ (Fin q)}
    (hv : v ∈ A) : lpProj p A v = v := by
  have h0 : lpDist p v (lpProj p A v) = 0 :=
    le_antisymm ((lpProj_isMinOn hp hA ⟨v, hv⟩ v hv).trans_eq (by simp [lpDist_def]))
      (lpDist_nonneg p _ _)
  exact eq_comm.mp (sub_eq_zero.mp ((lpNorm_eq_zero_iff hp).mp h0))

/-- For `v ∉ A`, the projection `ConvexVectorOpt.lpProj p A v` differs from `v`. -/
theorem lpProj_ne_of_notMem {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    {v : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A) : lpProj p A v ≠ v :=
  fun h ↦ hv (h ▸ lpProj_mem hp hA hAne v)

/-- First-order variational inequality for the $\ell_p$ closest-point projection: for `1 < p`,
nonempty compact convex `A`, and `v ∉ A`, the gradient `lpNormGrad p (lpProj p A v - v)` pairs
nonnegatively with `a - lpProj p A v` for every `a ∈ A`. -/
theorem inner_lpNormGrad_sub_lpProj_nonneg {q : ℕ} {p : ℝ} (hp : 1 < p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) {v : EuclideanSpace ℝ (Fin q)} (hv : v ∉ A)
    {a : EuclideanSpace ℝ (Fin q)} (ha : a ∈ A) :
    0 ≤ inner ℝ (lpNormGrad p (lpProj p A v - v)) (a - lpProj p A v) := by
  let y := lpProj p A v
  let z := y - v
  have hyA : y ∈ A := lpProj_mem hp.le hA hAne v
  have hz : z ≠ 0 := sub_ne_zero.mpr (lpProj_ne_of_notMem hp.le hA hAne hv)
  let γ : ℝ → EuclideanSpace ℝ (Fin q) := fun t ↦ z + t • (a - y)
  let φ : ℝ → ℝ := fun t ↦ lpNorm p (γ t)
  have hγ : HasDerivAt γ (a - y) 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (a - y)).const_add z
  have hγ0 : γ 0 = z := by simp [γ]
  have hφ : HasDerivAt φ (inner ℝ (lpNormGrad p z) (a - y)) 0 := by
    have hgrad := (hasGradientAt_lpNorm hp hz).hasFDerivAt
    rw [← hγ0] at hgrad
    simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply, hγ0] using
      hgrad.comp_hasDerivAt 0 hγ
  have hslope_nn : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    refine Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
    have hmem : (1 - t) • y + t • a ∈ A :=
      hAconv hyA ha (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hcomb : ((1 - t) • y + t • a) - v = γ t := by
      dsimp only [γ, z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hmin_t : φ 0 ≤ φ t := by
      have hdist := lpProj_isMinOn hp.le hA hAne v hmem
      dsimp only [Set.mem_ofPred_eq] at hdist
      rw [lpDist_def, lpDist_def, ← lpNorm_neg p (v - y), neg_sub,
        ← lpNorm_neg p (v - ((1 - t) • y + t • a)), neg_sub, hcomb] at hdist
      simpa [φ, γ, y, z] using hdist
    rw [zero_add, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hmin_t)
  exact ge_of_tendsto hφ.tendsto_slope_zero_right hslope_nn

/-- Global convexity of `v ↦ infLpDist p v A` when `1 ≤ p` and `A` is nonempty, compact, and
convex. -/
theorem convexOn_infLpDist {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) : ConvexOn ℝ Set.univ (fun v ↦ infLpDist p v A) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  let y₁ := lpProj p A v₁
  let y₂ := lpProj p A v₂
  have hy_mem : c₁ • y₁ + c₂ • y₂ ∈ A :=
    hAconv (lpProj_mem hp hA hAne v₁) (lpProj_mem hp hA hAne v₂) hc₁ hc₂ hsum
  calc infLpDist p (c₁ • v₁ + c₂ • v₂) A
      ≤ lpDist p (c₁ • v₁ + c₂ • v₂) (c₁ • y₁ + c₂ • y₂) := infLpDist_le_lpDist_of_mem hy_mem
    _ = lpNorm p (c₁ • (v₁ - y₁) + c₂ • (v₂ - y₂)) := by
        rw [lpDist_def]; congr 1; rw [smul_sub, smul_sub]; abel
    _ ≤ lpNorm p (c₁ • (v₁ - y₁)) + lpNorm p (c₂ • (v₂ - y₂)) := lpNorm_add_le hp _ _
    _ = c₁ * infLpDist p v₁ A + c₂ * infLpDist p v₂ A := by
        rw [lpNorm_smul hp, lpNorm_smul hp, abs_of_nonneg hc₁, abs_of_nonneg hc₂,
          ← lpDist_def, ← lpDist_def, ← infLpDist_eq_lpDist_lpProj hp hA hAne v₁,
          ← infLpDist_eq_lpDist_lpProj hp hA hAne v₂]

/-- Vertex attainment for `infLpDist p · A` on a nonempty convex polytope `P`: the maximum of
`x ↦ infLpDist p x A` over `P` is attained at some extreme point `v ∈ P.extremePoints ℝ`. -/
theorem exists_mem_extremePoints_isMaxOn_infLpDist {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {P A : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P) (hPne : P.Nonempty)
    (hA : IsCompact A) (hAne : A.Nonempty) (hAconv : Convex ℝ A) :
    ∃ v ∈ P.extremePoints ℝ, IsMaxOn (fun x ↦ infLpDist p x A) P v := by
  obtain ⟨S, hSP⟩ := (Convex.isPolytope_iff).mp hP
  have hPext_hull : convexHull ℝ (P.extremePoints ℝ) = P := by
    have hcl := closure_convexHull_extremePoints hP.isCompact hP.convex
    rwa [((S.finite_toSet.subset (hSP ▸ extremePoints_convexHull_subset)).isClosed_convexHull
      ℝ).closure_eq] at hcl
  obtain ⟨x₀, hx₀P, hx₀max⟩ :=
    hP.isCompact.exists_isMaxOn hPne (continuous_infLpDist hp A).continuousOn
  obtain ⟨v, hv, hxv⟩ := (convexOn_infLpDist hp hA hAne hAconv).exists_ge_of_mem_convexHull
    (Set.subset_univ _) (hPext_hull.symm ▸ hx₀P)
  exact ⟨v, hv, fun y hy ↦ (hx₀max hy).trans hxv⟩

/-- When `A ⊆ P` for nonempty compact sets `P` and `A`, the Hausdorff distance
`Metric.hausdorffDist P A` equals the directed Hausdorff distance
`Metric.directedHausdorffDist P A`. -/
theorem hausdorffDist_eq_directedHausdorffDist_of_subset {q : ℕ}
    {P A : Set (EuclideanSpace ℝ (Fin q))} (hP : IsCompact P) (hPne : P.Nonempty)
    (hA : IsCompact A) (hAne : A.Nonempty) (hsub : A ⊆ P) :
    Metric.hausdorffDist P A = Metric.directedHausdorffDist P A := by
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hP hPne hA hAne,
    (Metric.directedHausdorffDist_eq_zero_iff_subset hA hP.isClosed hPne).mpr hsub,
    max_eq_left Metric.directedHausdorffDist_nonneg]

/-- Vertex attainment of Hausdorff distance: for a convex polytope `P` containing a nonempty compact
convex set `A`, some extreme point `v ∈ P.extremePoints ℝ` attains
`Metric.infDist v A = Metric.hausdorffDist P A`. -/
theorem exists_mem_extremePoints_infDist_eq_hausdorffDist {q : ℕ}
    {P A : Set (EuclideanSpace ℝ (Fin q))} (hP : Convex.IsPolytope P) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAconv : Convex ℝ A) (hsub : A ⊆ P) :
    ∃ v ∈ P.extremePoints ℝ, Metric.infDist v A = Metric.hausdorffDist P A := by
  have hPne : P.Nonempty := hAne.mono hsub
  obtain ⟨v, hv, hvmax⟩ :=
    exists_mem_extremePoints_isMaxOn_infLpDist (p := 2) (by norm_num) hP hPne hA hAne hAconv
  obtain ⟨x₀, hx₀P, hx₀dir⟩ := Metric.exists_mem_infDist_eq_directedHausdorffDist hP.isCompact hPne
  rw [hausdorffDist_eq_directedHausdorffDist_of_subset hP.isCompact hPne hA hAne hsub]
  refine ⟨v, hv, le_antisymm
    (Metric.infDist_le_directedHausdorffDist hP.isCompact (extremePoints_subset hv)) ?_⟩
  rw [← hx₀dir, ← infLpDist_two_eq_infDist x₀ A, ← infLpDist_two_eq_infDist v A]
  exact hvmax hx₀P

/-- The $\ell_p$-Hausdorff distance between subsets `B, B'` of `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def lpHausdorffDist {q : ℕ} (p : ℝ)
    (B B' : Set (EuclideanSpace ℝ (Fin q))) : ℝ :=
  max (sSup ((infLpDist p · B') '' B)) (sSup ((infLpDist p · B) '' B'))

/-- Unfolding lemma for `ConvexVectorOpt.lpHausdorffDist`. -/
theorem lpHausdorffDist_def {q : ℕ} (p : ℝ) (B B' : Set (EuclideanSpace ℝ (Fin q))) :
    lpHausdorffDist p B B' =
      max (sSup ((infLpDist p · B') '' B)) (sSup ((infLpDist p · B) '' B')) := rfl

private lemma sSup_infLpDist_nonneg {q : ℕ} (p : ℝ)
    (B B' : Set (EuclideanSpace ℝ (Fin q))) : 0 ≤ sSup ((infLpDist p · B') '' B) :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ infLpDist_nonneg p _ _

/-- Nonnegativity of `ConvexVectorOpt.lpHausdorffDist`. -/
theorem lpHausdorffDist_nonneg {q : ℕ} (p : ℝ) (B B' : Set (EuclideanSpace ℝ (Fin q))) :
    0 ≤ lpHausdorffDist p B B' :=
  le_max_of_le_left (sSup_infLpDist_nonneg p B B')

/-- Symmetry of `ConvexVectorOpt.lpHausdorffDist`. -/
theorem lpHausdorffDist_comm {q : ℕ} (p : ℝ) (B B' : Set (EuclideanSpace ℝ (Fin q))) :
    lpHausdorffDist p B B' = lpHausdorffDist p B' B := max_comm _ _

/-- Identification of `lpHausdorffDist 2 B B'` with `Metric.hausdorffDist B B'` on nonempty
compact sets. -/
theorem lpHausdorffDist_two_eq_hausdorffDist {q : ℕ}
    {B B' : Set (EuclideanSpace ℝ (Fin q))} (hB : IsCompact B) (hBne : B.Nonempty)
    (hB' : IsCompact B') (hB'ne : B'.Nonempty) :
    lpHausdorffDist 2 B B' = Metric.hausdorffDist B B' := by
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hB hBne hB' hB'ne, lpHausdorffDist_def,
    Metric.directedHausdorffDist_def, Metric.directedHausdorffDist_def]
  simp [infLpDist_two_eq_infDist]

/-- When `B' ⊆ B`, `lpHausdorffDist p B B'` reduces to `sSup ((infLpDist p · B') '' B)`. -/
theorem lpHausdorffDist_eq_sSup_infLpDist_of_subset {q : ℕ} (p : ℝ)
    {B B' : Set (EuclideanSpace ℝ (Fin q))} (hsub : B' ⊆ B) :
    lpHausdorffDist p B B' = sSup ((infLpDist p · B') '' B) := by
  have hzero : sSup ((infLpDist p · B) '' B') = 0 := by
    refine le_antisymm ?_ (sSup_infLpDist_nonneg p B' B)
    rcases B'.eq_empty_or_nonempty with rfl | hB'ne
    · simp
    · exact csSup_le (hB'ne.image _) fun _ ⟨x, hx, hy⟩ ↦
        hy ▸ (infLpDist_le_lpDist_of_mem (hsub hx)).trans_eq (by simp [lpDist_def])
  rw [lpHausdorffDist_def, hzero, max_eq_left (sSup_infLpDist_nonneg p B B')]

/-- Left monotonicity of `lpHausdorffDist` for outer approximations containing `A`. -/
theorem lpHausdorffDist_mono_left {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {A B₁ B₂ : Set (EuclideanSpace ℝ (Fin q))} (hB₂ : IsCompact B₂) (hAB₁ : A ⊆ B₁)
    (hB : B₁ ⊆ B₂) : lpHausdorffDist p B₁ A ≤ lpHausdorffDist p B₂ A := by
  rw [lpHausdorffDist_eq_sSup_infLpDist_of_subset p hAB₁,
    lpHausdorffDist_eq_sSup_infLpDist_of_subset p (hAB₁.trans hB)]
  rcases B₁.eq_empty_or_nonempty with rfl | hB₁ne
  · simp [sSup_infLpDist_nonneg]
  · exact csSup_le_csSup (hB₂.image (continuous_infLpDist hp A)).bddAbove (hB₁ne.image _)
      (Set.image_mono hB)

/-- Lower comparison between `Metric.hausdorffDist` and `lpHausdorffDist` for `1 ≤ p`, `0 < q`. -/
theorem lpLowerConst_mul_hausdorffDist_le_lpHausdorffDist {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hq : 0 < q) {B B' : Set (EuclideanSpace ℝ (Fin q))} (hB : IsCompact B) (hBne : B.Nonempty)
    (hB' : IsCompact B') (hB'ne : B'.Nonempty) :
    lpLowerConst q * Metric.hausdorffDist B B' ≤ lpHausdorffDist p B B' := by
  have hdir_le : ∀ {C D : Set (EuclideanSpace ℝ (Fin q))},
      IsCompact C → C.Nonempty → D.Nonempty →
      lpLowerConst q * Metric.directedHausdorffDist C D ≤ sSup ((infLpDist p · D) '' C) := by
    intro C D hC hCne hDne
    obtain ⟨x, hxC, hxdir⟩ := Metric.exists_mem_infDist_eq_directedHausdorffDist hC hCne
    have hinf_le : lpLowerConst q * Metric.infDist x D ≤ infLpDist p x D := by
      rw [le_infLpDist hDne]; intro d hd
      calc lpLowerConst q * Metric.infDist x D
          ≤ lpLowerConst q * dist x d :=
            mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hd) (lpLowerConst_pos hq).le
        _ ≤ lpDist p x d := by
            rw [dist_eq_norm]; exact lpLowerConst_mul_norm_le_lpNorm hp hq (x - d)
    exact (hxdir ▸ hinf_le).trans
      (le_csSup (hC.image (continuous_infLpDist hp D)).bddAbove ⟨x, hxC, rfl⟩)
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hB hBne hB' hB'ne,
    mul_max_of_nonneg _ _ (lpLowerConst_pos hq).le]
  exact max_le_max (hdir_le hB hBne hB'ne) (hdir_le hB' hB'ne hBne)

/-- Upper comparison between `lpHausdorffDist` and `Metric.hausdorffDist` for `1 ≤ p`, `0 < q`. -/
theorem lpHausdorffDist_le_lpUpperConst_mul_hausdorffDist {q : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (hq : 0 < q) {B B' : Set (EuclideanSpace ℝ (Fin q))} (hB : IsCompact B) (hBne : B.Nonempty)
    (hB' : IsCompact B') (hB'ne : B'.Nonempty) :
    lpHausdorffDist p B B' ≤ lpUpperConst p q * Metric.hausdorffDist B B' := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hdir_le : ∀ {C D : Set (EuclideanSpace ℝ (Fin q))},
      IsCompact C → C.Nonempty → IsCompact D → D.Nonempty →
      sSup ((infLpDist p · D) '' C) ≤ lpUpperConst p q * Metric.directedHausdorffDist C D := by
    intro C D hC hCne hD hDne
    refine csSup_le (hCne.image _) fun _ ⟨x, hxC, hy⟩ ↦ ?_
    obtain ⟨d, hdD, hxd⟩ := hD.exists_infDist_eq_dist hDne x
    have hinf_le : infLpDist p x D ≤ lpUpperConst p q * Metric.infDist x D := by
      calc infLpDist p x D ≤ lpDist p x d := infLpDist_le_lpDist_of_mem hdD
        _ ≤ lpUpperConst p q * ‖x - d‖ := lpNorm_le_lpUpperConst_mul_norm hp hq (x - d)
        _ = lpUpperConst p q * Metric.infDist x D := by rw [← dist_eq_norm, ← hxd]
    exact hy ▸ hinf_le.trans (mul_le_mul_of_nonneg_left
      (Metric.infDist_le_directedHausdorffDist hC hxC) (lpUpperConst_pos hp0 hq).le)
  rw [← Metric.max_directedHausdorffDist_eq_hausdorffDist hB hBne hB' hB'ne,
    mul_max_of_nonneg _ _ (lpUpperConst_pos hp0 hq).le]
  exact max_le_max (hdir_le hB hBne hB' hB'ne) (hdir_le hB' hB'ne hB hBne)

end LpDistAndProj

end Papers.arxiv_2606_05617.ConvexVectorOpt

end
