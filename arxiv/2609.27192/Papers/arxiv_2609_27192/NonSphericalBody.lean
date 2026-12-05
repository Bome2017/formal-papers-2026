module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Myroshnychenko, Dmitry Ryabogin,
   Christos Saroglou, "On convex bodies with rotationally symmetric planar projections",
   arXiv:2609.27192, https://arxiv.org/abs/2609.27192. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus
public import PaperLib.Geometry.Convex.Tomography.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Non-Spherical Constant-Width Smooth Strictly Convex Bodies with Cubic Support Perturbation

For every ambient dimension $n \ge 3$ and small real parameter $\varepsilon$, this module constructs
the positively $1$-homogeneous cubic support perturbation
$$
  H_\varepsilon(x) =
  \begin{cases}
    0, & x = 0, \\
    \|x\| + \varepsilon \dfrac{x_0 x_1 x_2}{\|x\|^2}, & x \neq 0,
  \end{cases}
$$
on `EuclideanSpace ℝ (Fin n)` (restricting on the unit sphere $S^{n-1}$ to
$h_\varepsilon(u) = 1 + \varepsilon u_0 u_1 u_2$) and the associated convex body
$$
  K_\varepsilon = \{y \in \mathbb{R}^n \mid \forall v \in \mathbb{R}^n,\;
    \langle y, v \rangle \le H_\varepsilon(v)\}.
$$

For $|\varepsilon| < \frac{1}{20}$ (`Papers.arxiv_2609_27192.cubicSupportThreshold`), the
tangential Hessian of $H_\varepsilon$ is uniformly coercive on every hyperplane $u^\perp$
($u \in S^{n-1}$), so $H_\varepsilon$ is globally sublinear and convex, and $K_\varepsilon$ is a
full-dimensional, smooth (`ConvexBody.IsSmooth`, `ConvexBody.IsC2Plus`), strictly convex
(`StrictConvex`) body of constant width $2$ whose inner support function equals $H_\varepsilon$.
Whenever $\varepsilon \neq 0$, the oddness of the cubic harmonic $u_0 u_1 u_2$ forces
$K_\varepsilon$ to be neither centrally symmetric (`Convex.IsCentrallySymmetric`) nor a Euclidean
closed ball.

## Main declarations

- `Papers.arxiv_2609_27192.cubicSupportFun`: the positively $1$-homogeneous function
  $H_\varepsilon \colon \mathbb{R}^n \to \mathbb{R}$ ($n \ge 3$), together with sphere evaluation
  (`Papers.arxiv_2609_27192.cubicSupportFun_sphere`,
  `Papers.arxiv_2609_27192.cubicSupportFun_coe_sphere`), positive $1$-homogeneity
  (`Papers.arxiv_2609_27192.cubicSupportFun_smul_nonneg`), antipodal width identity
  (`Papers.arxiv_2609_27192.cubicSupportFun_add_neg`), global continuity
  (`Papers.arxiv_2609_27192.continuous_cubicSupportFun`), and punctured analytic / $C^\infty$
  smoothness (`Papers.arxiv_2609_27192.contDiffOn_cubicSupportFun`,
  `Papers.arxiv_2609_27192.contDiffOn_infty_cubicSupportFun`).
- `Papers.arxiv_2609_27192.cubicSupportThreshold`: uniform convexity threshold
  $\frac{1}{20} > 0$, independent of dimension $n \ge 3$.
- `Papers.arxiv_2609_27192.inner_fderiv_gradient_cubicSupportFun_pos`,
  `Papers.arxiv_2609_27192.inner_fderiv_gradient_cubicSupportFun_pos_of_forall_ne_smul`,
  `Papers.arxiv_2609_27192.inner_fderiv_gradient_cubicSupportFun_nonneg`,
  `Papers.arxiv_2609_27192.cubicSupportFun_add_le`,
  `Papers.arxiv_2609_27192.convexOn_cubicSupportFun`: tangential Hessian positivity on
  $S^{n-1}$, punctured-space Hessian nonnegativity, subadditivity, and global convexity of
  `Papers.arxiv_2609_27192.cubicSupportFun` for $|\varepsilon| < \frac{1}{20}$.
- `Papers.arxiv_2609_27192.cubicSupportBody`: the convex body $K_\varepsilon \subseteq
  \mathbb{R}^n$ for $|\varepsilon| < \frac{1}{20}$, with exact support function
  (`Papers.arxiv_2609_27192.innerSupportFun_cubicSupportBody`), nonempty interior
  (`Papers.arxiv_2609_27192.zero_mem_interior_cubicSupportBody`,
  `Papers.arxiv_2609_27192.nonempty_interior_cubicSupportBody`), unique support attainment
  (`Papers.arxiv_2609_27192.inner_eq_cubicSupportFun_iff`), strict convexity
  (`Papers.arxiv_2609_27192.strictConvex_cubicSupportBody`), smoothness
  (`Papers.arxiv_2609_27192.isSmooth_cubicSupportBody`,
  `Papers.arxiv_2609_27192.isC2Plus_cubicSupportBody`), constant width $2$
  (`Papers.arxiv_2609_27192.hasConstantWidth_cubicSupportBody`), non-central-symmetry /
  non-sphericity for $\varepsilon \neq 0$
  (`Papers.arxiv_2609_27192.not_isCentrallySymmetric_cubicSupportBody`,
  `Papers.arxiv_2609_27192.not_isOriginSymmetric_cubicSupportBody`,
  `Papers.arxiv_2609_27192.not_exists_closedBall_cubicSupportBody`), and the explicit witness
  `Papers.arxiv_2609_27192.exists_nonSpherical_constantWidth_cubicSupportBody`.

## Source correspondence

`RotTransSC2_revised.tex` (`arXiv:2609.27192v1`):
- Section 5.2, Theorem 5.4 (Non-spherical examples for $q = 3$, lines 1023--1059) and Section 1,
  Theorem 1.2 (`\label{cor-main}`, lines 151--153): construction of $h_\varepsilon(u) = 1 +
  \varepsilon u_1 u_2 u_3$ and $K_\varepsilon$ in all dimensions $n \ge 3$, establishing tangential
  Hessian positivity $\nabla^2_{S^{n-1}} h_\varepsilon + h_\varepsilon I > 0$, smoothness, strict
  convexity, constant width $2$, lack of central symmetry, and non-sphericity for small nonzero
  $\varepsilon$ (with $3$-fold rotational symmetry of planar projections proved via the equatorial
  Fourier mode analysis in the companion module).
-/

public section

namespace Papers.arxiv_2609_27192

open ConvexBody Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Section 1: The cubic support perturbation `cubicSupportFun` -/

/-- For $n \ge 3$ and $\varepsilon \in \mathbb{R}$, `cubicSupportFun hn ε` is the positively
$1$-homogeneous extension to $\mathbb{R}^n$ of the spherical profile
$u \mapsto 1 + \varepsilon u_0 u_1 u_2$: it takes value $0$ at the origin and
$\|x\| + \varepsilon x_0 x_1 x_2 / \|x\|^2$ for $x \neq 0$. -/
noncomputable def cubicSupportFun {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0
  else ‖x‖ + ε * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩ * x ⟨2, by omega⟩) / ‖x‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2609_27192.cubicSupportFun`. -/
theorem cubicSupportFun_def {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubicSupportFun hn ε x =
      if x = 0 then 0
      else ‖x‖ + ε * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩ * x ⟨2, by omega⟩) / ‖x‖ ^ 2 :=
  (rfl)

private def cubicCoordProd {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x ⟨0, by omega⟩ * x ⟨1, by omega⟩ * x ⟨2, by omega⟩

private noncomputable def cubicHomogeneous {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else cubicCoordProd hn x / ‖x‖ ^ 2

private lemma cubicSupportFun_eq_norm_add {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cubicSupportFun hn ε x = ‖x‖ + ε * cubicHomogeneous hn x := by
  by_cases hx : x = 0
  · simp [cubicSupportFun_def, cubicHomogeneous, hx]
  · simp [cubicSupportFun_def, cubicHomogeneous, cubicCoordProd, hx, mul_div_assoc]

private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma abs_cubicCoordProd_le {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    |cubicCoordProd hn x| ≤ ‖x‖ ^ 3 := by
  dsimp only [cubicCoordProd]
  rw [abs_mul, abs_mul, pow_three, ← mul_assoc]
  have h01 : |x ⟨0, by omega⟩| * |x ⟨1, by omega⟩| ≤ ‖x‖ * ‖x‖ :=
    mul_le_mul (abs_coord_le_norm x _) (abs_coord_le_norm x _) (abs_nonneg _) (norm_nonneg x)
  exact mul_le_mul h01 (abs_coord_le_norm x _) (abs_nonneg _) (mul_nonneg (norm_nonneg x)
    (norm_nonneg x))

private lemma abs_cubicHomogeneous_le_norm {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |cubicHomogeneous hn x| ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [cubicHomogeneous, hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hpos
    simp only [cubicHomogeneous, hx, ↓reduceIte]
    rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq, show ‖x‖ * ‖x‖ ^ 2 = ‖x‖ ^ 3 by ring]
    exact abs_cubicCoordProd_le hn x

private lemma cubicHomogeneous_neg {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    cubicHomogeneous hn (-x) = -cubicHomogeneous hn x := by
  by_cases hx : x = 0
  · simp [cubicHomogeneous, hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    simp only [cubicHomogeneous, hx, hnx, ↓reduceIte, cubicCoordProd, PiLp.neg_apply, norm_neg]
    ring

private lemma cubicHomogeneous_smul_nonneg {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) :
    cubicHomogeneous hn (c • x) = c * cubicHomogeneous hn x := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [cubicHomogeneous]
  · by_cases hx : x = 0
    · simp [cubicHomogeneous, hx]
    · have hcx : c • x ≠ 0 := smul_ne_zero hc_pos.ne' hx
      have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      simp only [cubicHomogeneous, hx, hcx, ↓reduceIte, cubicCoordProd, PiLp.smul_apply,
        smul_eq_mul, norm_smul, Real.norm_of_nonneg hc_pos.le]
      field_simp [hc_pos.ne', hx_norm]

private lemma contDiff_cubicCoordProd {n : ℕ} (hn : 3 ≤ n) :
    ContDiff ℝ ⊤ (cubicCoordProd hn) := by
  have hproj (i : Fin n) : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((hproj ⟨0, by omega⟩).mul (hproj ⟨1, by omega⟩)).mul (hproj ⟨2, by omega⟩)

private lemma contDiffOn_cubicHomogeneous {n : ℕ} (hn : 3 ≤ n) :
    ContDiffOn ℝ ⊤ (cubicHomogeneous hn) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  have hinv : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2)⁻¹)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    (contDiff_norm_sq ℝ).contDiffOn.inv fun x hx ↦ (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  refine ((contDiff_cubicCoordProd hn).contDiffOn.mul hinv).congr fun x hx ↦ ?_
  have hx0 : x ≠ 0 := hx
  simp [cubicHomogeneous, hx0, div_eq_mul_inv]

private lemma continuous_cubicHomogeneous {n : ℕ} (hn : 3 ≤ n) :
    Continuous (cubicHomogeneous hn) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have h0 : cubicHomogeneous hn 0 = 0 := by simp [cubicHomogeneous]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun y ↦ norm_nonneg _) (fun y ↦ ?_)
      (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n)) |>.trans (by simp))
    simpa only [Real.norm_eq_abs] using abs_cubicHomogeneous_le_norm hn y
  · exact ((contDiffOn_cubicHomogeneous hn).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hx)).continuousAt

@[simp, grind =]
theorem cubicSupportFun_zero {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) :
    cubicSupportFun hn ε 0 = 0 := by
  simp [cubicSupportFun_def]

/-- Off the origin, `cubicSupportFun hn ε x` equals
`‖x‖ + ε * (x 0 * x 1 * x 2) / ‖x‖ ^ 2`. -/
theorem cubicSupportFun_of_ne_zero {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    cubicSupportFun hn ε x =
      ‖x‖ + ε * (x ⟨0, by omega⟩ * x ⟨1, by omega⟩ * x ⟨2, by omega⟩) / ‖x‖ ^ 2 := by
  simp only [cubicSupportFun_def, hx, ↓reduceIte]

@[simp, grind =]
theorem cubicSupportFun_zero_left {n : ℕ} (hn : 3 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    cubicSupportFun hn 0 x = ‖x‖ := by
  rw [cubicSupportFun_eq_norm_add, zero_mul, add_zero]

/-- On the unit sphere `‖u‖ = 1`, `cubicSupportFun hn ε u` evaluates to
`1 + ε * u 0 * u 1 * u 2`. -/
theorem cubicSupportFun_sphere {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    cubicSupportFun hn ε u =
      1 + ε * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ * u ⟨2, by omega⟩ := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  rw [cubicSupportFun_of_ne_zero hn ε hu0, hu, one_pow, div_one]
  ring

@[simp, grind =]
theorem cubicSupportFun_coe_sphere {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    cubicSupportFun hn ε (u : EuclideanSpace ℝ (Fin n)) =
      1 + ε * (u : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩ *
        (u : EuclideanSpace ℝ (Fin n)) ⟨1, by omega⟩ *
        (u : EuclideanSpace ℝ (Fin n)) ⟨2, by omega⟩ :=
  cubicSupportFun_sphere hn ε (norm_eq_of_mem_sphere u)

/-- Positive $1$-homogeneity: `cubicSupportFun hn ε (c • x) = c * cubicSupportFun hn ε x` for
all `0 ≤ c`. -/
theorem cubicSupportFun_smul_nonneg {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) :
    cubicSupportFun hn ε (c • x) = c * cubicSupportFun hn ε x := by
  rw [cubicSupportFun_eq_norm_add, cubicSupportFun_eq_norm_add, norm_smul,
    Real.norm_of_nonneg hc, cubicHomogeneous_smul_nonneg hn hc]
  ring

/-- Negating the direction reverses the sign of the perturbation parameter `ε`. -/
theorem cubicSupportFun_neg {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubicSupportFun hn ε (-x) = cubicSupportFun hn (-ε) x := by
  rw [cubicSupportFun_eq_norm_add, cubicSupportFun_eq_norm_add, norm_neg,
    cubicHomogeneous_neg]
  ring

/-- Antipodal directional sum: `cubicSupportFun hn ε x + cubicSupportFun hn ε (-x) = 2 * ‖x‖`
for every `x : EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem cubicSupportFun_add_neg {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cubicSupportFun hn ε x + cubicSupportFun hn ε (-x) = 2 * ‖x‖ := by
  rw [cubicSupportFun_eq_norm_add, cubicSupportFun_eq_norm_add, norm_neg,
    cubicHomogeneous_neg]
  ring

/-- Global continuity of `cubicSupportFun hn ε` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_cubicSupportFun {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) :
    Continuous (cubicSupportFun hn ε) := by
  rw [show cubicSupportFun hn ε = fun x ↦ ‖x‖ + ε * cubicHomogeneous hn x from
    funext (cubicSupportFun_eq_norm_add hn ε)]
  exact continuous_norm.add (continuous_const.mul (continuous_cubicHomogeneous hn))

/-- Real-analytic smoothness (`ContDiffOn ℝ ⊤`) of `cubicSupportFun hn ε` on the punctured space
`{0}ᶜ`. -/
theorem contDiffOn_cubicSupportFun {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) :
    ContDiffOn ℝ ⊤ (cubicSupportFun hn ε)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [show cubicSupportFun hn ε = fun x ↦ ‖x‖ + ε * cubicHomogeneous hn x from
    funext (cubicSupportFun_eq_norm_add hn ε)]
  have hnorm : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  exact hnorm.add (contDiffOn_const.mul (contDiffOn_cubicHomogeneous hn))

/-- Smoothness (`C^∞`) of `cubicSupportFun hn ε` on the punctured space `{0}ᶜ`. -/
theorem contDiffOn_infty_cubicSupportFun {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cubicSupportFun hn ε)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  (contDiffOn_cubicSupportFun hn ε).of_le le_top

/-! ### Section 2: Explicit tangential Hessian bound and convexity threshold -/

/-- Dimension-independent threshold $\frac{1}{20}$ below which `cubicSupportFun hn ε` has
strictly positive definite tangential Hessian on the unit sphere $S^{n-1}$ for every $n \ge 3$. -/
noncomputable def cubicSupportThreshold : ℝ := 1 / 20

/-- Definitional unfolding of `Papers.arxiv_2609_27192.cubicSupportThreshold`. -/
theorem cubicSupportThreshold_def : cubicSupportThreshold = 1 / 20 := (rfl)

/-- Strict positivity of `Papers.arxiv_2609_27192.cubicSupportThreshold`. -/
theorem cubicSupportThreshold_pos : 0 < cubicSupportThreshold := by
  rw [cubicSupportThreshold_def]
  norm_num

section HessianCalculus

private noncomputable def cubicCoordGrad {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  (x i₁ * x i₂) • EuclideanSpace.single i₀ (1 : ℝ) +
    (x i₀ * x i₂) • EuclideanSpace.single i₁ (1 : ℝ) +
    (x i₀ * x i₁) • EuclideanSpace.single i₂ (1 : ℝ)

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) =
      fun y ↦ ⟪EuclideanSpace.single i (1 : ℝ), y⟫ := by
    ext y
    simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt

private lemma hasGradientAt_cubicCoordProd {n : ℕ} (hn : 3 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (cubicCoordProd hn) (cubicCoordGrad hn x) x := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hd01 := (hasFDerivAt_coord i₀ x).mul (hasFDerivAt_coord i₁ x)
  have hd := hd01.mul (hasFDerivAt_coord i₂ x)
  change HasFDerivAt (cubicCoordProd hn) _ x at hd
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  dsimp only [Pi.mul_apply, cubicCoordGrad, i₀, i₁, i₂]
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, innerSL_apply_apply,
    inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left, smul_eq_mul]
  ring

private lemma hasFDerivAt_inv_norm_sq {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2)⁻¹)
      ((-2 * ((‖x‖ ^ 2) ^ 2)⁻¹) • innerSL ℝ x) x := by
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hcomp := (hasDerivAt_inv hsq_pos.ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2)⁻¹) _ x at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma gradient_cubicHomogeneous_eq {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (cubicHomogeneous hn) x =
      (‖x‖ ^ 2)⁻¹ • cubicCoordGrad hn x -
        (2 * cubicCoordProd hn x * ((‖x‖ ^ 2) ^ 2)⁻¹) • x := by
  have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ cubicCoordProd hn y * (‖y‖ ^ 2)⁻¹) =ᶠ[𝓝 x]
      cubicHomogeneous hn := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx] with y hy
    have hy0 : y ≠ 0 := hy
    simp [cubicHomogeneous, hy0, div_eq_mul_inv]
  have hdP := (hasGradientAt_cubicCoordProd hn x).hasFDerivAt
  have hdInv := hasFDerivAt_inv_norm_sq hx
  have hmul_raw := hdP.mul hdInv
  change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ cubicCoordProd hn y * (‖y‖ ^ 2)⁻¹) _ x
    at hmul_raw
  have hmul := hmul_raw.congr_of_eventuallyEq hev.symm
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, innerSL_apply_apply,
    inner_sub_left, real_inner_smul_left, smul_eq_mul]
  ring

private lemma inner_fderiv_cubicCoordGrad {n : ℕ} (hn : 3 ≤ n)
    (u w : EuclideanSpace ℝ (Fin n)) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    ⟪fderiv ℝ (cubicCoordGrad hn) u w, w⟫ =
      2 * (u i₂ * w i₀ * w i₁ + u i₁ * w i₀ * w i₂ + u i₀ * w i₁ * w i₂) := by
  intro i₀ i₁ i₂
  have hd12 := ((hasFDerivAt_coord i₁ u).mul (hasFDerivAt_coord i₂ u)).smul_const
    (EuclideanSpace.single i₀ (1 : ℝ))
  have hd02 := ((hasFDerivAt_coord i₀ u).mul (hasFDerivAt_coord i₂ u)).smul_const
    (EuclideanSpace.single i₁ (1 : ℝ))
  have hd01 := ((hasFDerivAt_coord i₀ u).mul (hasFDerivAt_coord i₁ u)).smul_const
    (EuclideanSpace.single i₂ (1 : ℝ))
  have hd := (hd12.add hd02).add hd01
  change HasFDerivAt (cubicCoordGrad hn) _ u at hd
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
    inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
    star_trivial, smul_eq_mul]
  ring

private lemma inner_fderiv_gradient_cubicHomogeneous_unit_orth {n : ℕ} (hn : 3 ≤ n)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (huw : ⟪u, w⟫ = 0) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    ⟪fderiv ℝ (gradient (cubicHomogeneous hn)) u w, w⟫ =
      2 * (u i₂ * w i₀ * w i₁ + u i₁ * w i₀ * w i₂ + u i₀ * w i₁ * w i₂) -
        2 * (u i₀ * u i₁ * u i₂) * ‖w‖ ^ 2 := by
  intro i₀ i₁ i₂
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let α : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (‖y‖ ^ 2)⁻¹
  let β : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 2 * cubicCoordProd hn y * ((‖y‖ ^ 2) ^ 2)⁻¹
  have hev : gradient (cubicHomogeneous hn) =ᶠ[𝓝 u]
      fun y ↦ α y • cubicCoordGrad hn y - β y • y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hu0] with y hy using
      gradient_cubicHomogeneous_eq hn hy
  have hα : HasFDerivAt α ((-2 * ((‖u‖ ^ 2) ^ 2)⁻¹) • innerSL ℝ u) u :=
    hasFDerivAt_inv_norm_sq hu0
  have hGP_diff : DifferentiableAt ℝ (cubicCoordGrad hn) u := by
    unfold cubicCoordGrad
    have hp (k : Fin n) : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y k) u :=
      (hasFDerivAt_coord k u).differentiableAt
    exact (((hp i₁).mul (hp i₂)).smul_const _ |>.add
      (((hp i₀).mul (hp i₂)).smul_const _)).add (((hp i₀).mul (hp i₁)).smul_const _)
  have hβ_diff : DifferentiableAt ℝ β u := by
    have hP : DifferentiableAt ℝ (cubicCoordProd hn) u :=
      (hasGradientAt_cubicCoordProd hn u).differentiableAt
    have hsq2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2) ^ 2) u :=
      ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.differentiableAt).pow 2
    have hne : (‖u‖ ^ 2) ^ 2 ≠ 0 := by rw [hu]; norm_num
    exact ((differentiableAt_const (2 : ℝ)).mul hP).mul (hsq2.inv hne)
  have hcomb := (hα.smul hGP_diff.hasFDerivAt).sub (hβ_diff.hasFDerivAt.smul (hasFDerivAt_id u))
  change HasFDerivAt (fun y ↦ α y • cubicCoordGrad hn y - β y • y) _ u at hcomb
  rw [hev.fderiv_eq, hcomb.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, huw, mul_zero, zero_smul,
    add_zero, α, β, hu, one_pow, inv_one, one_smul, mul_one, id_eq]
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, huw, mul_zero,
    add_zero, real_inner_self_eq_norm_sq, inner_fderiv_cubicCoordGrad hn u w]
  rfl

private lemma abs_inner_fderiv_gradient_cubicHomogeneous_le {n : ℕ} (hn : 3 ≤ n)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (huw : ⟪u, w⟫ = 0) :
    |⟪fderiv ℝ (gradient (cubicHomogeneous hn)) u w, w⟫| ≤ 8 * ‖w‖ ^ 2 := by
  rw [inner_fderiv_gradient_cubicHomogeneous_unit_orth hn hu huw]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have hu_le (i : Fin n) : |u i| ≤ 1 := by simpa only [hu] using abs_coord_le_norm u i
  have hw_le (i : Fin n) : |w i| ≤ ‖w‖ := abs_coord_le_norm w i
  have hterm (i j k : Fin n) : |u i * w j * w k| ≤ ‖w‖ ^ 2 := by
    rw [abs_mul, abs_mul, sq]
    have hww : |w j| * |w k| ≤ ‖w‖ * ‖w‖ :=
      mul_le_mul (hw_le j) (hw_le k) (abs_nonneg _) (norm_nonneg w)
    calc |u i| * |w j| * |w k| = |u i| * (|w j| * |w k|) := mul_assoc _ _ _
      _ ≤ 1 * (‖w‖ * ‖w‖) :=
          mul_le_mul (hu_le i) hww (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = ‖w‖ * ‖w‖ := one_mul _
  have hprod : |u i₀ * u i₁ * u i₂| ≤ 1 := by
    simpa only [cubicCoordProd, hu, one_pow] using abs_cubicCoordProd_le hn u
  have hprod_w : |(u i₀ * u i₁ * u i₂) * ‖w‖ ^ 2| ≤ ‖w‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
    exact (mul_le_mul_of_nonneg_right hprod (sq_nonneg ‖w‖)).trans_eq (one_mul _)
  have h1 := hterm i₂ i₀ i₁
  have h2 := hterm i₁ i₀ i₂
  have h3 := hterm i₀ i₁ i₂
  have hsum : |u i₂ * w i₀ * w i₁ + u i₁ * w i₀ * w i₂ + u i₀ * w i₁ * w i₂| ≤ 3 * ‖w‖ ^ 2 :=
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  rw [show 2 * (u ⟨0, by omega⟩ * u ⟨1, by omega⟩ * u ⟨2, by omega⟩) * ‖w‖ ^ 2 =
    2 * ((u i₀ * u i₁ * u i₂) * ‖w‖ ^ 2) by dsimp only [i₀, i₁, i₂]; ring]
  have hdiff := abs_sub (2 * (u i₂ * w i₀ * w i₁ + u i₁ * w i₀ * w i₂ + u i₀ * w i₁ * w i₂))
    (2 * ((u i₀ * u i₁ * u i₂) * ‖w‖ ^ 2))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdiff
  dsimp only [i₀, i₁, i₂] at hsum hprod_w hdiff
  linarith

private lemma fderiv_gradient_norm_unit_orth {n : ℕ}
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (huw : ⟪u, w⟫ = 0) :
    fderiv ℝ (gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)) u w = w := by
  have hnorm_diff : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ (contDiffAt_norm (n := 2) ℝ hx).contDiffWithinAt
  have hnorm_hom : ∀ (x : EuclideanSpace ℝ (Fin n)) (c : ℝ), 0 ≤ c → ‖c • x‖ = c * ‖x‖ :=
    fun x c hc ↦ by rw [norm_smul, Real.norm_of_nonneg hc]
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  let w_sub : (ℝ ∙ u)ᗮ := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr huw⟩
  have hcoe := coe_tangentialHessian_eq hnorm_diff hnorm_hom hu0 w_sub
  rw [tangentialHessian_norm_eq_id hu] at hcoe
  exact hcoe.symm

private lemma inner_fderiv_gradient_cubicSupportFun_unit_orth_ge {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (huw : ⟪u, w⟫ = 0) :
    (1 - 8 * |ε|) * ‖w‖ ^ 2 ≤
      ⟪fderiv ℝ (gradient (cubicSupportFun hn ε)) u w, w⟫ := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have hnorm_diff : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ (contDiffAt_norm (n := 2) ℝ hx).contDiffWithinAt
  have hF_diff : ContDiffOn ℝ 2 (cubicHomogeneous hn)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    (contDiffOn_cubicHomogeneous hn).of_le le_top
  have hgrad_diff (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (hf : ContDiffOn ℝ 2 f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) :
      DifferentiableAt ℝ (gradient f) u :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearEquiv
      |>.differentiableAt).comp u
      (((hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu0)).fderiv_right
        le_rfl).differentiableAt one_ne_zero)
  have hev_grad : gradient (cubicSupportFun hn ε) =ᶠ[𝓝 u]
      fun y ↦ gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y +
        ε • gradient (cubicHomogeneous hn) y := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hu0] with y hy
    have hy0 : y ≠ 0 := hy
    have hd_norm : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y :=
      (hnorm_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy0)).differentiableAt
        (by simp)
    have hd_F : DifferentiableAt ℝ (cubicHomogeneous hn) y :=
      (hF_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy0)).differentiableAt
        (by simp)
    rw [show cubicSupportFun hn ε = fun z ↦ ‖z‖ + ε * cubicHomogeneous hn z from
      funext (cubicSupportFun_eq_norm_add hn ε)]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      rw [map_add, map_smul]
      exact hd_norm.hasGradientAt.hasFDerivAt.add
        (hd_F.hasGradientAt.hasFDerivAt.const_mul ε))).gradient
  have hfd := ((hgrad_diff _ hnorm_diff).hasFDerivAt.add
    ((hgrad_diff _ hF_diff).hasFDerivAt.const_smul ε))
  change HasFDerivAt
    (fun y ↦ gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y +
      ε • gradient (cubicHomogeneous hn) y) _ u at hfd
  rw [hev_grad.fderiv_eq, hfd.fderiv, add_apply, smul_apply,
    fderiv_gradient_norm_unit_orth hu huw, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_smul_left]
  have hbound : |ε * ⟪fderiv ℝ (gradient (cubicHomogeneous hn)) u w, w⟫| ≤
      8 * |ε| * ‖w‖ ^ 2 := by
    rw [abs_mul]
    calc |ε| * |⟪fderiv ℝ (gradient (cubicHomogeneous hn)) u w, w⟫|
        ≤ |ε| * (8 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (abs_inner_fderiv_gradient_cubicHomogeneous_le hn hu huw)
            (abs_nonneg ε)
      _ = 8 * |ε| * ‖w‖ ^ 2 := by ring
  linarith [(abs_le.mp hbound).1]

private lemma inner_fderiv_gradient_cubicSupportFun_decomp {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    let u_hat : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    let v_perp : EuclideanSpace ℝ (Fin n) := v - ⟪u_hat, v⟫ • u_hat
    ⟪fderiv ℝ (gradient (cubicSupportFun hn ε)) u v, v⟫ =
      ‖u‖⁻¹ * ⟪fderiv ℝ (gradient (cubicSupportFun hn ε)) u_hat v_perp, v_perp⟫ := by
  intro u_hat v_perp
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu_hat_norm : ‖u_hat‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
  have hu_hat_ne : u_hat ≠ 0 :=
    fun h0 ↦ by rw [h0, norm_zero] at hu_hat_norm; norm_num at hu_hat_norm
  have hh_diff : ContDiffOn ℝ 2 (cubicSupportFun hn ε)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    (contDiffOn_cubicSupportFun hn ε).of_le le_top
  have hh_hom : ∀ (x : EuclideanSpace ℝ (Fin n)) (c : ℝ), 0 ≤ c →
      cubicSupportFun hn ε (c • x) = c * cubicSupportFun hn ε x :=
    fun x _ hc ↦ cubicSupportFun_smul_nonneg hn ε hc x
  have hu_scale : u = ‖u‖ • u_hat := by
    dsimp only [u_hat]
    rw [smul_smul, mul_inv_cancel₀ hupos.ne', one_smul]
  have hH_scale : fderiv ℝ (gradient (cubicSupportFun hn ε)) u =
      ‖u‖⁻¹ • fderiv ℝ (gradient (cubicSupportFun hn ε)) u_hat := by
    conv_lhs => rw [hu_scale]
    exact fderiv_gradient_smul_of_pos hh_diff hh_hom hu_hat_ne hupos
  have hTu : fderiv ℝ (gradient (cubicSupportFun hn ε)) u_hat u_hat = 0 :=
    fderiv_gradient_self hh_diff hh_hom hu_hat_ne
  have hv_eq : v = v_perp + ⟪u_hat, v⟫ • u_hat := by dsimp only [v_perp]; abel
  rw [hH_scale, smul_apply, real_inner_smul_left]
  congr 1
  conv_lhs => rw [hv_eq]
  rw [map_add, map_smul, hTu, smul_zero, add_zero, inner_add_right, real_inner_smul_right,
    inner_fderiv_gradient_symm hh_diff hu_hat_ne v_perp u_hat, hTu, inner_zero_right,
    mul_zero, add_zero]

end HessianCalculus

/-- For $|\varepsilon| < \frac{1}{20}$, every nonzero vector $u \in \mathbb{R}^n \setminus \{0\}$,
and every vector $v \notin \mathbb{R} \cdot u$ not collinear with $u$, the Hessian quadratic form
$\langle D(\nabla H_\varepsilon)(u) v, v \rangle$ is strictly positive. -/
theorem inner_fderiv_gradient_cubicSupportFun_pos {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∉ ℝ ∙ u) :
    0 < ⟪fderiv ℝ (gradient (cubicSupportFun hn ε)) u v, v⟫ := by
  rw [inner_fderiv_gradient_cubicSupportFun_decomp hn ε hu v]
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set u_hat : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
  set v_perp : EuclideanSpace ℝ (Fin n) := v - ⟪u_hat, v⟫ • u_hat
  have hu_hat_norm : ‖u_hat‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hupos.le), inv_mul_cancel₀ hupos.ne']
  have horth : ⟪u_hat, v_perp⟫ = 0 := by
    dsimp only [v_perp]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_hat_norm,
      one_pow, mul_one, sub_self]
  have hv_perp_ne : v_perp ≠ 0 := fun h0 ↦ hv <| by
    have hv_eq : v = (⟪u_hat, v⟫ * ‖u‖⁻¹) • u := by
      calc v = ⟪u_hat, v⟫ • u_hat := sub_eq_zero.mp h0
        _ = (⟪u_hat, v⟫ * ‖u‖⁻¹) • u := by dsimp only [u_hat]; rw [smul_smul]
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  have hcoerc : 0 < 1 - 8 * |ε| := by
    rw [cubicSupportThreshold_def] at hε
    linarith
  have hlb := inner_fderiv_gradient_cubicSupportFun_unit_orth_ge hn ε hu_hat_norm horth
  exact mul_pos (inv_pos.mpr hupos)
    (lt_of_lt_of_le (mul_pos hcoerc (sq_pos_of_pos (norm_pos_iff.mpr hv_perp_ne))) hlb)

/-- Scalar-multiple form of
`Papers.arxiv_2609_27192.inner_fderiv_gradient_cubicSupportFun_pos`: if $u \neq 0$ and
$v \neq c \cdot u$ for every $c \in \mathbb{R}$, then
$\langle D(\nabla H_\varepsilon)(u) v, v \rangle > 0$. -/
theorem inner_fderiv_gradient_cubicSupportFun_pos_of_forall_ne_smul {n : ℕ} (hn : 3 ≤ n)
    {ε : ℝ} (hε : |ε| < cubicSupportThreshold) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    {v : EuclideanSpace ℝ (Fin n)} (hv : ∀ c : ℝ, v ≠ c • u) :
    0 < ⟪fderiv ℝ (gradient (cubicSupportFun hn ε)) u v, v⟫ :=
  inner_fderiv_gradient_cubicSupportFun_pos hn hε hu fun hmem ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    exact hv c rfl

/-- For $|\varepsilon| < \frac{1}{20}$, the Hessian of `cubicSupportFun hn ε` is positive
semidefinite at every nonzero point $u \in \mathbb{R}^n \setminus \{0\}$. -/
theorem inner_fderiv_gradient_cubicSupportFun_nonneg {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪fderiv ℝ (gradient (cubicSupportFun hn ε)) u v, v⟫ := by
  by_cases hv : v ∈ ℝ ∙ u
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, real_inner_smul_left, real_inner_smul_right,
      fderiv_gradient_self ((contDiffOn_cubicSupportFun hn ε).of_le le_top)
        (fun x t ht ↦ cubicSupportFun_smul_nonneg hn ε ht x) hu,
      inner_zero_left, mul_zero, mul_zero]
  · exact (inner_fderiv_gradient_cubicSupportFun_pos hn hε hu hv).le

/-- Subadditivity of `cubicSupportFun hn ε` on `EuclideanSpace ℝ (Fin n)` for
$|\varepsilon| < \frac{1}{20}$. -/
theorem cubicSupportFun_add_le {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) (x y : EuclideanSpace ℝ (Fin n)) :
    cubicSupportFun hn ε (x + y) ≤ cubicSupportFun hn ε x + cubicSupportFun hn ε y := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  exact subadd_of_tangentialHessian_nonneg hdim
    ((contDiffOn_cubicSupportFun hn ε).of_le le_top)
    (fun z c hc ↦ cubicSupportFun_smul_nonneg hn ε hc z)
    (fun u v ↦ inner_fderiv_gradient_cubicSupportFun_nonneg hn hε
      (fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at h1; norm_num at h1)
      (v : EuclideanSpace ℝ (Fin n)))
    x y

/-- Global convexity of `cubicSupportFun hn ε` on `EuclideanSpace ℝ (Fin n)` for
$|\varepsilon| < \frac{1}{20}$. -/
theorem convexOn_cubicSupportFun {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    ConvexOn ℝ Set.univ (cubicSupportFun hn ε) :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (cubicSupportFun_add_le hn hε (a • x) (b • y)).trans_eq
      (by simp [cubicSupportFun_smul_nonneg hn ε ha x,
        cubicSupportFun_smul_nonneg hn ε hb y])⟩

/-! ### Section 3: The convex body `cubicSupportBody` and its geometric properties -/

/-- For $n \ge 3$ and $|\varepsilon| < \frac{1}{20}$, `cubicSupportBody hn hε` is the nonempty
compact convex body $\{y \in \mathbb{R}^n \mid \forall v,\; \langle y, v \rangle \le
H_\varepsilon(v)\}$ with inner support function `cubicSupportFun hn ε`. -/
noncomputable def cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  ofInnerSupportFun (cubicSupportFun hn ε)
    (fun x _ hc ↦ cubicSupportFun_smul_nonneg hn ε hc x)
    (cubicSupportFun_add_le hn hε)

/-- Definitional unfolding of `Papers.arxiv_2609_27192.cubicSupportBody`. -/
theorem cubicSupportBody_def {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    cubicSupportBody hn hε =
      ofInnerSupportFun (cubicSupportFun hn ε)
        (fun x _ hc ↦ cubicSupportFun_smul_nonneg hn ε hc x)
        (cubicSupportFun_add_le hn hε) :=
  (rfl)

@[simp, grind =]
theorem coe_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n))) =
      {y : EuclideanSpace ℝ (Fin n) | ∀ v, ⟪y, v⟫ ≤ cubicSupportFun hn ε v} := by
  rw [cubicSupportBody_def, coe_ofInnerSupportFun]

@[simp, grind =]
theorem mem_cubicSupportBody {n : ℕ} {hn : 3 ≤ n} {ε : ℝ}
    {hε : |ε| < cubicSupportThreshold} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ cubicSupportBody hn hε ↔ ∀ v, ⟪y, v⟫ ≤ cubicSupportFun hn ε v := by
  rw [cubicSupportBody_def, mem_ofInnerSupportFun]

/-- Exact support-function recovery: the inner support function of `cubicSupportBody hn hε` is
`cubicSupportFun hn ε`. -/
@[simp, grind =]
theorem innerSupportFun_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    (cubicSupportBody hn hε).innerSupportFun = cubicSupportFun hn ε :=
  innerSupportFun_ofInnerSupportFun _ _ _

/-- On the unit sphere `‖u‖ = 1`, the inner support function of `cubicSupportBody hn hε` equals
`1 + ε * u 0 * u 1 * u 2`. -/
theorem innerSupportFun_cubicSupportBody_sphere {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    (cubicSupportBody hn hε).innerSupportFun u =
      1 + ε * u ⟨0, by omega⟩ * u ⟨1, by omega⟩ * u ⟨2, by omega⟩ := by
  rw [innerSupportFun_cubicSupportBody, cubicSupportFun_sphere hn ε hu]

private lemma one_sub_abs_mul_norm_le_cubicSupportFun {n : ℕ} (hn : 3 ≤ n) (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (1 - |ε|) * ‖v‖ ≤ cubicSupportFun hn ε v := by
  rw [cubicSupportFun_eq_norm_add]
  have hb : |ε * cubicHomogeneous hn v| ≤ |ε| * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_cubicHomogeneous_le_norm hn v) (abs_nonneg ε)
  linarith [(abs_le.mp hb).1]

/-- The origin $0$ lies in the topological interior of `cubicSupportBody hn hε`. -/
theorem zero_mem_interior_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      interior (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n))) := by
  have hr : 0 < 1 - |ε| := by
    rw [cubicSupportThreshold_def] at hε
    linarith
  refine mem_interior.mpr ⟨Metric.ball 0 (1 - |ε|), ?_, isOpen_ball, Metric.mem_ball_self hr⟩
  intro y hy
  refine mem_cubicSupportBody.mpr fun v ↦ ?_
  have hy_le : ‖y‖ ≤ 1 - |ε| := (mem_ball_zero_iff.mp hy).le
  calc ⟪y, v⟫ ≤ ‖y‖ * ‖v‖ := real_inner_le_norm y v
    _ ≤ (1 - |ε|) * ‖v‖ := mul_le_mul_of_nonneg_right hy_le (norm_nonneg v)
    _ ≤ cubicSupportFun hn ε v := one_sub_abs_mul_norm_le_cubicSupportFun hn ε v

/-- Full-dimensionality: `cubicSupportBody hn hε` has nonempty interior in $\mathbb{R}^n$. -/
theorem nonempty_interior_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    (interior (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n)))).Nonempty :=
  ⟨0, zero_mem_interior_cubicSupportBody hn hε⟩

/-- For $|\varepsilon| < \frac{1}{20}$, `cubicSupportBody hn hε` is a $C^2_+$ convex body. -/
theorem isC2Plus_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    (cubicSupportBody hn hε).IsC2Plus := by
  rw [isC2Plus_iff, innerSupportFun_cubicSupportBody]
  refine ⟨(contDiffOn_cubicSupportFun hn ε).of_le le_top, fun u v hv ↦ ?_⟩
  have hu0 : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere u
    rw [h0, norm_zero] at h1
    norm_num at h1
  refine inner_fderiv_gradient_cubicSupportFun_pos hn hε hu0 fun hmem ↦ hv ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have horth : ⟪(u : EuclideanSpace ℝ (Fin n)), (v : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
  rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
    one_pow, mul_one] at horth
  exact Subtype.ext (by rw [← hc, horth, zero_smul]; rfl)

/-- For every nonzero direction $u \neq 0$, `gradient (cubicSupportFun hn ε) u` belongs to
`cubicSupportBody hn hε`. -/
theorem gradient_cubicSupportFun_mem {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    gradient (cubicSupportFun hn ε) u ∈ cubicSupportBody hn hε :=
  mem_cubicSupportBody.mpr fun v ↦
    inner_gradient_le_of_subadd ((contDiffOn_cubicSupportFun hn ε).of_le le_top)
      (fun x _ hc ↦ cubicSupportFun_smul_nonneg hn ε hc x)
      (cubicSupportFun_add_le hn hε) hu v

/-- Unique support attainment: for any $u \neq 0$ and $y \in K_\varepsilon$,
$\langle y, u \rangle = H_\varepsilon(u)$ holds if and only if
$y = \nabla H_\varepsilon(u)$. -/
theorem inner_eq_cubicSupportFun_iff {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) {u y : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (hy : y ∈ cubicSupportBody hn hε) :
    ⟪y, u⟫ = cubicSupportFun hn ε u ↔ y = gradient (cubicSupportFun hn ε) u := by
  have hh_diff : ContDiffOn ℝ 2 (cubicSupportFun hn ε)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
    (contDiffOn_cubicSupportFun hn ε).of_le le_top
  refine ⟨fun hatt ↦ ?_, fun hy_eq ↦ ?_⟩
  · have hfd : DifferentiableAt ℝ (cubicSupportFun hn ε) u :=
      (hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).differentiableAt
        (by simp)
    have hmin : IsLocalMin (fun v : EuclideanSpace ℝ (Fin n) ↦ cubicSupportFun hn ε v - ⟪y, v⟫)
        u :=
      Filter.Eventually.of_forall fun v ↦ by
        change cubicSupportFun hn ε u - ⟪y, u⟫ ≤ cubicSupportFun hn ε v - ⟪y, v⟫
        linarith [mem_cubicSupportBody.mp hy v, hatt]
    have hzero := hmin.fderiv_eq_zero
    have hd := hfd.hasFDerivAt.sub
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) y).hasFDerivAt
    change HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin n) ↦ cubicSupportFun hn ε v - ⟪y, v⟫) _ u at hd
    rw [hd.fderiv] at hzero
    have heq := sub_eq_zero.mp hzero
    have hgrad := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm heq
    simpa [gradient] using hgrad.symm
  · rw [hy_eq]
    exact inner_gradient_self_eq hh_diff
      (fun x _ hc ↦ cubicSupportFun_smul_nonneg hn ε hc x) hu

private lemma eq_gradient_of_isOuterNormal {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) {y u : EuclideanSpace ℝ (Fin n)}
    (hu : (cubicSupportBody hn hε).IsOuterNormal y u) :
    y = gradient (cubicSupportFun hn ε) u := by
  have hu_norm : ‖u‖ = 1 := hu.norm_eq_one
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hatt : ⟪y, u⟫ = cubicSupportFun hn ε u := by
    rw [← innerSupportFun_cubicSupportBody hn hε]
    refine le_antisymm ((cubicSupportBody hn hε).inner_le_innerSupportFun u hu.mem) ?_
    refine (cubicSupportBody hn hε).innerSupportFun_le_iff.mpr fun w hw ↦ ?_
    rw [real_inner_comm u w, real_inner_comm u y]
    exact hu.inner_le hw
  exact (inner_eq_cubicSupportFun_iff hn hε hu0 hu.mem).mp hatt

/-- Strict convexity of `cubicSupportBody hn hε` for $|\varepsilon| < \frac{1}{20}$. -/
theorem strictConvex_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    StrictConvex ℝ (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [strictConvex_iff_no_segment_frontier]
  intro x hx z hz hseg
  set m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z
  have hm_seg : m ∈ openSegment ℝ x z :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_fr : m ∈ frontier (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n))) :=
    hseg hm_seg
  obtain ⟨u, hu⟩ := (cubicSupportBody hn hε).exists_isOuterNormal
    (nonempty_interior_cubicSupportBody hn hε) hm_fr
  have hu_norm : ‖u‖ = 1 := hu.norm_eq_one
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hx_mem : x ∈ cubicSupportBody hn hε :=
    show x ∈ (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n))) from
      (cubicSupportBody hn hε).isClosed.closure_eq ▸ frontier_subset_closure hx
  have hz_mem : z ∈ cubicSupportBody hn hε :=
    show z ∈ (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n))) from
      (cubicSupportBody hn hε).isClosed.closure_eq ▸ frontier_subset_closure hz
  have hm_eq := eq_gradient_of_isOuterNormal hn hε hu
  have hm_att : ⟪m, u⟫ = cubicSupportFun hn ε u :=
    (inner_eq_cubicSupportFun_iff hn hε hu0 hu.mem).mpr hm_eq
  have hx_le : ⟪x, u⟫ ≤ cubicSupportFun hn ε u := mem_cubicSupportBody.mp hx_mem u
  have hz_le : ⟪z, u⟫ ≤ cubicSupportFun hn ε u := mem_cubicSupportBody.mp hz_mem u
  have hmid_inner : ⟪m, u⟫ = (1 / 2 : ℝ) * ⟪x, u⟫ + (1 / 2 : ℝ) * ⟪z, u⟫ := by
    dsimp only [m]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hx_att : ⟪x, u⟫ = cubicSupportFun hn ε u := by linarith
  have hz_att : ⟪z, u⟫ = cubicSupportFun hn ε u := by linarith
  have hx_grad := (inner_eq_cubicSupportFun_iff hn hε hu0 hx_mem).mp hx_att
  have hz_grad := (inner_eq_cubicSupportFun_iff hn hε hu0 hz_mem).mp hz_att
  exact hx_grad.trans hz_grad.symm

/-- Smoothness (`ConvexBody.IsSmooth`): every boundary point of `cubicSupportBody hn hε` admits a
unique outer unit normal. -/
theorem isSmooth_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    (cubicSupportBody hn hε).IsSmooth := by
  rw [isSmooth_iff]
  refine ⟨nonempty_interior_cubicSupportBody hn hε, fun y hy ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := (cubicSupportBody hn hε).exists_isOuterNormal
    (nonempty_interior_cubicSupportBody hn hε) hy
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  have hgrad_eq : gradient (cubicSupportBody hn hε).innerSupportFun u =
      gradient (cubicSupportBody hn hε).innerSupportFun u₀ := by
    rw [innerSupportFun_cubicSupportBody]
    exact (eq_gradient_of_isOuterNormal hn hε hu).symm.trans
      (eq_gradient_of_isOuterNormal hn hε hu₀)
  refine (isC2Plus_cubicSupportBody hn hε).gradient_injOn_sphere (fun v hv ↦ ?_)
    hu.norm_eq_one hu₀.norm_eq_one hgrad_eq
  rw [innerSupportFun_cubicSupportBody]
  have hlb := one_sub_abs_mul_norm_le_cubicSupportFun hn ε v
  rw [hv, mul_one] at hlb
  have hpos : 0 < 1 - |ε| := by
    rw [cubicSupportThreshold_def] at hε
    linarith
  exact hpos.trans_le hlb

/-- Constant width $2$: `cubicSupportBody hn hε` has constant directional width $2$ in every unit
direction. -/
theorem hasConstantWidth_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) :
    (cubicSupportBody hn hε).HasConstantWidth 2 := by
  rw [hasConstantWidth_iff]
  intro f hf
  let u : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [LinearIsometryEquiv.norm_map, hf]
  have hf_eq : f = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply f).symm
  rw [width_def, hf_eq, ← map_neg, ← innerSupportFun_eq_supportFun_toDual,
    ← innerSupportFun_eq_supportFun_toDual, innerSupportFun_cubicSupportBody,
    cubicSupportFun_add_neg, hu, mul_one]

/-- Non-central-symmetry: for $\varepsilon \neq 0$ and $|\varepsilon| < \frac{1}{20}$, the convex
body `cubicSupportBody hn hε` is not centrally symmetric about any point in $\mathbb{R}^n$. -/
theorem not_isCentrallySymmetric_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) (hε_ne : ε ≠ 0) :
    ¬ Convex.IsCentrallySymmetric
      (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n))) := by
  intro hcs
  obtain ⟨c, hc⟩ := Convex.isCentrallySymmetric_iff_forall.mp hcs
  have hlin (v : EuclideanSpace ℝ (Fin n)) : ⟪c, v⟫ = ε * cubicHomogeneous hn v := by
    have hge (w : EuclideanSpace ℝ (Fin n)) :
        2 * ⟪c, w⟫ ≤ cubicSupportFun hn ε w - cubicSupportFun hn ε (-w) := by
      obtain ⟨x, hx, hxw⟩ := (cubicSupportBody hn hε).exists_mem_inner_eq_innerSupportFun (-w)
      rw [innerSupportFun_cubicSupportBody, inner_neg_right] at hxw
      have hsym_mem : 2 • c - x ∈ cubicSupportBody hn hε := hc x hx
      have hle := mem_cubicSupportBody.mp hsym_mem w
      rw [inner_sub_left, two_smul, inner_add_left] at hle
      linarith
    have h1 := hge v
    have h2 := hge (-v)
    rw [inner_neg_right, neg_neg] at h2
    have hdiff : cubicSupportFun hn ε v - cubicSupportFun hn ε (-v) =
        2 * (ε * cubicHomogeneous hn v) := by
      rw [cubicSupportFun_eq_norm_add, cubicSupportFun_eq_norm_add, norm_neg,
        cubicHomogeneous_neg]
      ring
    linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have he_zero (k : Fin n) : ⟪c, EuclideanSpace.single k (1 : ℝ)⟫ = 0 := by
    let ek : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1
    have hprod0 : cubicCoordProd hn ek = 0 := by
      dsimp only [cubicCoordProd, ek]
      by_cases hk0 : i₀ = k
      · have hk1 : i₁ ≠ k := fun h1 ↦ by
          have hv := congrArg Fin.val (hk0.trans h1.symm)
          simp [i₀, i₁] at hv
        simp [i₁, hk1]
      · simp [i₀, hk0]
    have hhom0 : cubicHomogeneous hn ek = 0 := by
      by_cases h0 : ek = 0 <;> simp [cubicHomogeneous, h0, hprod0]
    change ⟪c, ek⟫ = 0
    rw [hlin ek, hhom0, mul_zero]
  let w : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single i₀ 1 + EuclideanSpace.single i₁ 1 + EuclideanSpace.single i₂ 1
  have hw0 : w ⟨0, by omega⟩ = 1 := by simp [w, i₀, i₁, i₂]
  have hw1 : w ⟨1, by omega⟩ = 1 := by simp [w, i₀, i₁, i₂]
  have hw2 : w ⟨2, by omega⟩ = 1 := by simp [w, i₀, i₁, i₂]
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, PiLp.zero_apply] at hw0; norm_num at hw0
  have hFw_pos : 0 < cubicHomogeneous hn w := by
    simp only [cubicHomogeneous, hw_ne, ↓reduceIte, cubicCoordProd, hw0, hw1, hw2, mul_one]
    exact div_pos zero_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
  have hcw : ⟪c, w⟫ = 0 := by
    dsimp only [w]
    rw [inner_add_right, inner_add_right, he_zero i₀, he_zero i₁, he_zero i₂, add_zero, add_zero]
  have hprod_zero : ε * cubicHomogeneous hn w = 0 := (hlin w).symm.trans hcw
  exact (mul_ne_zero hε_ne hFw_pos.ne') hprod_zero

/-- In particular, for $\varepsilon \neq 0$ and $|\varepsilon| < \frac{1}{20}$,
`cubicSupportBody hn hε` is not origin-symmetric. -/
theorem not_isOriginSymmetric_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) (hε_ne : ε ≠ 0) :
    ¬ (cubicSupportBody hn hε).IsOriginSymmetric := fun hsym ↦
  not_isCentrallySymmetric_cubicSupportBody hn hε hε_ne hsym.isCentrallySymmetric

/-- Non-sphericity: for $\varepsilon \neq 0$ and $|\varepsilon| < \frac{1}{20}$,
`cubicSupportBody hn hε` is not equal to any Euclidean closed ball $\overline{B}(c, r)$. -/
theorem not_exists_closedBall_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε : |ε| < cubicSupportThreshold) (hε_ne : ε ≠ 0) :
    ¬ ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      (cubicSupportBody hn hε : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall c r := by
  rintro ⟨c, r, hball⟩
  exact not_isCentrallySymmetric_cubicSupportBody hn hε hε_ne
    (hball ▸ Convex.isCentrallySymmetric_closedBall c r)

/-- Concrete non-vacuity and existence summary in every dimension $n \ge 3$: there exists a smooth,
strictly convex, non-centrally-symmetric, non-spherical convex body in $\mathbb{R}^n$ of constant
width $2$ realized explicitly as `cubicSupportBody hn` at $\varepsilon = \frac{1}{40}$. -/
theorem exists_nonSpherical_constantWidth_cubicSupportBody {n : ℕ} (hn : 3 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsSmooth ∧
      StrictConvex ℝ (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      K.HasConstantWidth 2 ∧
      ¬ Convex.IsCentrallySymmetric (K : Set (EuclideanSpace ℝ (Fin n))) ∧
      ¬ ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        (K : Set (EuclideanSpace ℝ (Fin n))) = Metric.closedBall c r := by
  have hε : |(1 / 40 : ℝ)| < cubicSupportThreshold := by
    rw [cubicSupportThreshold_def]
    norm_num
  have hε_ne : (1 / 40 : ℝ) ≠ 0 := by norm_num
  exact ⟨cubicSupportBody hn hε,
    isSmooth_cubicSupportBody hn hε,
    strictConvex_cubicSupportBody hn hε,
    hasConstantWidth_cubicSupportBody hn hε,
    not_isCentrallySymmetric_cubicSupportBody hn hε hε_ne,
    not_exists_closedBall_cubicSupportBody hn hε hε_ne⟩

end Papers.arxiv_2609_27192
